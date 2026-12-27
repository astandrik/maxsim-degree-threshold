import MaxSim.Branch

/-! Threshold decisions under a numerical gap. A promise on the unrestricted
objective is deliberately not used to resolve a strict cap's exact equality. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Model
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype I] [Fintype J] [Nonempty J]
variable (M : Model I J E)

def eitherSide (T δ : ℝ) : Prop :=
  (∃ X, M.feasible X ∧ T + δ ≤ M.score X) ∨
    (∀ X, M.feasible X → M.score X ≤ T - δ)

def filterScore (i : I) (j : J) := M.totalHi - M.rowHi i + M.upper i j

def screen (T δ : ℝ) (u : I → J → ℝ) (i : I) (j : J) := T + δ/2 < u i j

/-- Discard sufficiently small approximate upper endpoints. This cannot add neighbours. -/
theorem screen_sub {T δ : ℝ} (hd : 0 < δ) (u : I → J → ℝ)
    (hu : ∀ i j, |u i j - M.filterScore i j| ≤ δ/8) {i : I} {j : J}
    (hs : screen T δ u i j) : M.edge T i j := by
  change T ≤ M.filterScore i j
  unfold screen at hs
  linarith [(abs_le.mp (hu i j)).2]

theorem screen_keep {T δ : ℝ} (hd : 0 < δ) (u : I → J → ℝ)
    (hu : ∀ i j, |u i j - M.filterScore i j| ≤ δ/8)
    {X : J → E} (ok : M.feasible X) (high : T+δ ≤ M.score X)
    {i : I} {j : J} (maxim : M.row X i = ⟪M.q i,X j⟫) : screen T δ u i j := by
  have h : T+δ ≤ M.filterScore i j := M.winner_edge ok high maxim
  unfold screen
  linarith [(abs_le.mp (hu i j)).1]

/-- A rounded two-slot decision. The score of each admissible matching may be
approximated. Only full routing values need error at most δ/4 in this statement. -/
theorem rounded_threshold {T δ : ℝ} (hd : 0 < δ) (hr : ∀ j, 0 ≤ M.r j)
    (deg : M.light T 2) (sep : M.eitherSide T δ)
    (u : I → J → ℝ) (hu : ∀ i j, |u i j - M.filterScore i j| ≤ δ/8)
    (w : (I → J) → (I → Bool) → ℝ)
    (hw : ∀ f b, M.routing T f b → |w f b - (M.totalHi - M.cost T f b)| ≤ δ/4) :
    (∃ X, M.feasible X ∧ T ≤ M.score X) ↔
      ∃ f b, (∀ i, screen T δ u i (f i)) ∧ Function.Injective (fun i ↦ (f i,b i)) ∧
        T < w f b := by
  classical
  constructor
  · rintro ⟨X,hx,p⟩
    obtain ⟨Y,hy,high⟩ : ∃ Y, M.feasible Y ∧ T+δ ≤ M.score Y := by
      rcases sep with yes|no
      · exact yes
      · exact False.elim (by linarith [no X hx])
    choose f hf using M.row_winner Y
    have keep (i : I) := M.screen_keep hd u hu hy high (hf i)
    obtain ⟨b,route,eq⟩ := M.cheapest_slots deg (fun i ↦ M.screen_sub hd u hu (keep i))
    have lb : T+δ ≤ M.value f := by
      apply high.trans
      unfold score
      simp_rw [hf]
      exact M.value_ub f hy
    exact ⟨f,b,keep,route.2,by linarith [(abs_le.mp (hw f b route)).1]⟩
  · rintro ⟨f,b,keep,inj,high⟩
    have route : M.routing T f b :=
      ⟨fun i ↦ M.screen_sub hd u hu (keep i),inj⟩
    obtain ⟨X,hx,le⟩ := M.value_lb hr f
    rcases sep with yes|no
    · obtain ⟨Y,hy,ly⟩ := yes
      exact ⟨Y,hy,by linarith⟩
    · exfalso
      linarith [no X hx,M.routing_cost hr deg route,(abs_le.mp (hw f b route)).2]

/-- This version needs only numbers computed on the retained subgraph. It avoids
computing the exact degree of a column with one surviving neighbour. -/
theorem rounded_offers [DecidableEq J] {T δ : ℝ} (hd : 0 < δ) (hr : ∀ j, 0 ≤ M.r j)
    (sep : M.eitherSide T δ)
    (u : I → J → ℝ) (hu : ∀ i j, |u i j - M.filterScore i j| ≤ δ/8)
    (w : J → Finset I → ℝ)
    (hw : ∀ f, (∀ i, screen T δ u i (f i)) →
      |(∑ j, w j (fibre f j)) - M.value f| ≤ δ/4) :
    (∃ X, M.feasible X ∧ T ≤ M.score X) ↔
      ∃ f, (∀ i, screen T δ u i (f i)) ∧ T < ∑ j, w j (fibre f j) := by
  constructor
  · rintro ⟨X,hx,p⟩
    rcases sep with ⟨Y,hy,h⟩|no
    · choose f hf using M.row_winner Y
      have keep (i : I) := M.screen_keep hd u hu hy h (hf i)
      have lb : T+δ ≤ M.value f := by
        apply h.trans
        unfold score
        simp_rw [hf]
        exact M.value_ub f hy
      exact ⟨f,keep,by linarith [(abs_le.mp (hw f keep)).1]⟩
    · exact False.elim (by linarith [no X hx])
  · rintro ⟨f,keep,h⟩
    rcases sep with ⟨Y,hy,h⟩|no
    · exact ⟨Y,hy,by linarith⟩
    · obtain ⟨X,hx,le⟩ := M.value_lb hr f
      exact False.elim (by linarith [no X hx,(abs_le.mp (hw f keep)).2])

open scoped Classical in
theorem promised_matching [DecidableEq I] [DecidableEq J] {T δ : ℝ}
    (hd : 0 < δ) (hr : ∀ j, 0 ≤ M.r j) (deg : M.light T 2) (sep : M.eitherSide T δ)
    (u : I → J → ℝ) (hu : ∀ i j, |u i j - M.filterScore i j| ≤ δ/8)
    (w : J → Finset I → ℝ)
    (hw : ∀ f, (∀ i, screen T δ u i (f i)) →
      |(∑ j, w j (fibre f j)) - M.value f| ≤ δ/4) :
    let G := fun j ↦ univ.filter fun i ↦ screen T δ u i j
    (∀ j, #(G j) ≤ 2) ∧
    ((∃ X, M.feasible X ∧ T ≤ M.score X) ↔
      ∃ A P, Branch.matching G (fun _ ↦ ∅) A P ∧ T < Branch.weight w A P) := by
  intro G
  have sm (j : J) : #(G j) ≤ 2 := by
    apply le_trans _ (deg j)
    apply card_le_card
    intro i hi
    exact (M.mem_neighbours).mpr (M.screen_sub hd u hu (mem_filter.mp hi).2)
  have small : Branch.small G (fun _ ↦ ∅) :=
    ⟨fun _ ↦ empty_subset _,fun j ↦ by simpa using sm j⟩
  refine ⟨sm,?_⟩
  rw [M.rounded_offers hd hr sep u hu w hw,← Branch.assignment_iff w (T < ·) small]
  simp [G]

end MaxSim.Model
