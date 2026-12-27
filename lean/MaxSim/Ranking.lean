import MaxSim.Pivot

/-! Ordered top-k with scores. The map of winning IDs to exact scores determines
the sorted answer, including the order of ties. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D B : Type}

namespace Ranking
open OrderDual
variable [Fintype D] [LinearOrder D]

/-- Scores are compared first, smaller IDs win ties. -/
def key (d : D) (v : ℝ) : ℝ ×ₗ Dᵒᵈ := toLex (v, toDual d)

omit [Fintype D] in
theorem key_mono (d : D) : Monotone (key d) := by
  intro x y le
  rcases le.eq_or_lt with e|lt
  · exact le_of_eq (congrArg _ e)
  · exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl lt))

def higher (s : D → ℝ) (d : D) (v : ℝ) : Finset D := by
  classical
  exact univ.filter (fun e ↦ e ≠ d ∧ key d v < key e (s e))

theorem higher_iff {s : D → ℝ} {d e : D} {v : ℝ} :
    e ∈ higher s d v ↔ e ≠ d ∧ key d v < key e (s e) := by
  simp [higher]

/-- A document with score v enters when all others are at s. -/
def pass (k : ℕ) (s : D → ℝ) (d : D) (v : ℝ) : Prop := #(higher s d v) < k

theorem pass_mono (k : ℕ) (s : D → ℝ) (d : D) : Monotone (pass k s d) := by
  intro a b le h
  exact lt_of_le_of_lt (card_le_card (by
    intro e he
    obtain ⟨h₁,h₂⟩ := higher_iff.mp he
    exact higher_iff.mpr ⟨h₁, (key_mono d le).trans_lt h₂⟩)) h

/-- Graph of the ordered output, indexed by document IDs. -/
def output (k : ℕ) (s : D → ℝ) (d : D) : Option ℝ := by
  classical
  exact if pass k s d (s d) then some (s d) else none

theorem output_some {k : ℕ} {s : D → ℝ} {d : D} {x : ℝ} :
    output k s d = some x ↔ pass k s d (s d) ∧ s d = x := by
  classical
  by_cases h : pass k s d (s d) <;> simp [output,h]

theorem dominates {k : ℕ} {s x : D → ℝ} (lo : s ≤ x)
    {d e : D} {z : ℝ} (hd : pass k x d (x d)) (h : key d (x d) ≤ key e z) :
    pass k s e z := by
  suffices higher s e z ⊆ higher x d (x d) from (card_le_card this).trans_lt hd
  intro f hf
  have ord := h.trans_lt ((higher_iff.mp hf).2.trans_le (key_mono f (lo f)))
  exact higher_iff.mpr ⟨by rintro rfl; exact (lt_irrefl _ ord),ord⟩

theorem keep {k : ℕ} {s x y : D → ℝ} (lo : s ≤ x)
    (a : ∀ d, pass k s d (x d) → x d = y d)
    (b : ∀ d, pass k s d (y d) → y d = x d)
    {d : D} {z : ℝ} (hx : output k x d = some z) : output k y d = some z := by
  obtain ⟨hd, hz⟩ := output_some.mp hx
  have eq := a d (dominates lo hd le_rfl)
  refine output_some.mpr ⟨?_,eq.symm.trans hz⟩
  suffices higher y d (y d) ⊆ higher x d (x d) from (card_le_card this).trans_lt hd
  intro e he
  obtain ⟨hne,hgt⟩ := higher_iff.mp he
  rw [← eq] at hgt
  have e' := b e (dominates lo hd hgt.le)
  exact higher_iff.mpr ⟨hne,by rwa [← e']⟩

theorem stable {k : ℕ} {s x y : D → ℝ} (lx : s ≤ x) (ly : s ≤ y)
    (a : ∀ d, pass k s d (x d) → x d = y d)
    (b : ∀ d, pass k s d (y d) → y d = x d) :
    output k x = output k y := by
  funext d
  cases hx : output k x d with
  | some v => exact (keep lx a b hx).symm
  | none =>
    cases hy : output k y d with
    | none => rfl
    | some v => exact hx.symm.trans (keep ly b a hy)

end Ranking

namespace Model
variable [Fintype I] [Fintype J] [Nonempty J] (M : Model I J E)

/-- A feasible background attaining the score minimum, not a sum of independent lows. -/
theorem minimum [FiniteDimensional ℝ E] (hr : ∀ j, 0 ≤ M.r j) :
    ∃ X, M.feasible X ∧ ∀ Y, M.feasible Y → M.score X ≤ M.score Y := by
  have compact : IsCompact {X | M.feasible X} := by
    have eq : {X | M.feasible X} =
        Set.univ.pi (fun j ↦ Metric.closedBall (M.c j) (M.r j)) := by
      ext X
      simp [Set.mem_pi,feasible,Metric.mem_closedBall,dist_eq_norm]
    rw [eq]
    exact isCompact_univ_pi fun j ↦ isCompact_closedBall _ _
  have cont : Continuous M.score := by
    unfold score row
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have h : Continuous (univ.sup' (univ_nonempty (α := J))
        (fun j (X : J → E) ↦ ⟪M.q i, X j⟫)) := by
      exact Continuous.finset_sup' _ fun j _ ↦
        (continuous_const (y := M.q i)).inner (continuous_apply j)
    convert h using 1
    funext X
    rw [Finset.sup'_apply]
  exact compact.exists_isMinOn ⟨M.c, fun j ↦ by simpa using hr j⟩ cont.continuousOn

/-- Telescoping over changed positions, without a generic-position assumption. -/
theorem agree_on_needed (win : ℝ → Prop) (hwin : Monotone win)
    {X Y : J → E} (hx : M.feasible X) (hy : M.feasible Y)
    (ok : ∀ j, M.needed win j → X j = Y j) (pass : win (M.score X)) :
    M.score X = M.score Y := by
  classical
  suffices ∀ s : Finset J, ∀ Z, M.feasible Z →
      (∀ p, p ∉ s → X p = Z p) → (∀ p, M.needed win p → X p = Z p) →
      M.score X = M.score Z by
    exact this univ Y hy (by simp) ok
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Z _ same _
    exact congrArg M.score (funext fun p ↦ same p (notMem_empty _))
  | @insert j s hj ih =>
    intro Z hz same ok'
    let V := Function.update Z j (X j)
    have vj : V j = X j := by simp [V]
    have ve : ∀ p, p ≠ j → V p = Z p := fun p h ↦ Function.update_of_ne h _ _
    have hv : M.feasible V := by
      intro p
      by_cases h : p = j
      · simpa [h,vj] using hx j
      · rw [ve p h]
        exact hz p
    have ev : M.score X = M.score V := by
      apply ih V hv
      · intro p h
        by_cases e : p = j
        · subst p; exact vj.symm
        · rw [ve p e]; exact same p (by simp [e,h])
      · intro p h
        by_cases e : p = j
        · subst p; exact vj.symm
        · rw [ve p e]; exact ok' p h
    rw [ev] at pass ⊢
    by_contra hn
    have need : M.needed win j := by
      rcases lt_or_gt_of_ne hn with lt|gt
      · exact ⟨Z,V,hz,hv,fun p h ↦ (ve p h).symm,hwin lt.le pass,lt⟩
      · exact ⟨V,Z,hv,hz,ve,pass,gt⟩
    apply hn
    apply congrArg
    funext p
    by_cases e : p = j
    · subst p; exact vj.trans (ok' j need)
    · exact ve p e

end Model

namespace Ranking
variable {Cols : D → Type} [Fintype I] [Fintype D] [LinearOrder D]
variable [∀ d, Fintype (Cols d)] [∀ d, Nonempty (Cols d)]
variable (M : ∀ d, Model I (Cols d) E)

/-- A lower background exists simultaneously since the world is a product. -/
def floors (v : D → ℝ) : Prop :=
  ∀ d, (∃ X, (M d).feasible X ∧ (M d).score X = v d) ∧
    ∀ Y, (M d).feasible Y → v d ≤ (M d).score Y

omit [LinearOrder D] [Fintype D] in
theorem floors_exist [FiniteDimensional ℝ E] (hr : ∀ d j, 0 ≤ (M d).r j) :
    ∃ v, floors M v := by
  choose X f l using fun d ↦ (M d).minimum (hr d)
  exact ⟨fun d ↦ (M d).score (X d),fun d ↦ ⟨⟨X d,f d,rfl⟩,l d⟩⟩

def scores (X : ∀ d, Cols d → E) : D → ℝ := fun d ↦ (M d).score (X d)

/-- Block IDs can cover several tokens. Values are fixed before a world is revealed. -/
def sufficient (k : ℕ) (block : ∀ d, Cols d → B) (buy : Set B) : Prop :=
  ∀ X Y : (∀ d, Cols d → E), (∀ d, (M d).feasible (X d)) → (∀ d, (M d).feasible (Y d)) →
    (∀ d j, block d j ∈ buy → X d j = Y d j) →
    output k (scores M X) = output k (scores M Y)

def required (k : ℕ) (block : ∀ d, Cols d → B) (v : D → ℝ) : Set B :=
  {b | ∃ d j i, block d j = b ∧
    (M d).prefixTest (pass k v d) i ((M d).upper i j)}

theorem suff_of_need (k : ℕ) (block : ∀ d, Cols d → B) (buy : Set B)
    {v : D → ℝ} (hv : floors M v)
    (cover : ∀ d j, (M d).needed (pass k v d) j → block d j ∈ buy) :
    sufficient M k block buy := by
  intro X Y hx hy same
  apply stable (s := v)
  · exact fun d ↦ (hv d).2 _ (hx d)
  · exact fun d ↦ (hv d).2 _ (hy d)
  · exact fun d ↦ (M d).agree_on_needed _ (pass_mono k v d) (hx d) (hy d)
      fun j h ↦ same d j (cover d j h)
  · exact fun d ↦ (M d).agree_on_needed _ (pass_mono k v d) (hy d) (hx d)
      fun j h ↦ (same d j (cover d j h)).symm

theorem need_of_suff (k : ℕ) (block : ∀ d, Cols d → B) (buy : Set B)
    {v : D → ℝ} (hv : floors M v) (suf : sufficient M k block buy) (d : D) (j : Cols d)
    (need : (M d).needed (pass k v d) j) : block d j ∈ buy := by
  classical
  obtain ⟨X,Y,hx,hy,same,win,lt⟩ := need
  choose Z hz low using fun a ↦ (hv a).1
  let A := Function.update Z d X
  let B' := Function.update Z d Y
  have ad : A d = X := by simp [A]
  have bd : B' d = Y := by simp [B']
  have ae : ∀ a, a ≠ d → A a = Z a := fun a h ↦ Function.update_of_ne h _ _
  have be : ∀ a, a ≠ d → B' a = Z a := fun a h ↦ Function.update_of_ne h _ _
  have good : output k (scores M A) d = some ((M d).score X) := by
    have eq : scores M A d = (M d).score X := by simp [scores,ad]
    refine output_some.mpr ⟨?_,eq⟩
    suffices higher (scores M A) d (scores M A d) ⊆ higher v d ((M d).score X)
      from (card_le_card this).trans_lt win
    intro a ha
    obtain ⟨ne,h⟩ := higher_iff.mp ha
    have ea : scores M A a = v a := by simp [scores,ae a ne,low]
    exact higher_iff.mpr ⟨ne,by rwa [eq,ea] at h⟩
  by_contra miss
  have oo : output k (scores M A) = output k (scores M B') := by
    apply suf
    · intro a
      by_cases e : a = d
      · subst a; rwa [ad]
      · rw [ae a e]; exact hz a
    · intro a
      by_cases e : a = d
      · subst a; rwa [bd]
      · rw [be a e]; exact hz a
    · intro a p h
      by_cases e : a = d
      · subst a
        rw [ad,bd]
        exact same p (by rintro rfl; exact miss h)
      · rw [ae a e,be a e]
  rw [oo] at good
  have h := (output_some.mp good).2
  unfold scores at h
  rw [bd] at h
  exact lt.ne h

/-- A batch computes the exact scored ranking on all completions iff it contains
the union of the indicated row prefixes, mapped to block identifiers. -/
theorem least_iff [∀ d, Nontrivial (Cols d)] (k : ℕ) (block : ∀ d, Cols d → B) (buy : Set B)
    {v : D → ℝ} (hv : floors M v)
    (hq : ∀ d i, (M d).q i ≠ 0) (hr : ∀ d j, 0 < (M d).r j) :
    sufficient M k block buy ↔ required M k block v ⊆ buy := by
  constructor
  · intro h b hb
    obtain ⟨d,j,i,rfl,t⟩ := hb
    exact need_of_suff M k block buy hv h d j
      (((M d).needed_iff _ (pass_mono _ _ _) (hq d) (hr d) j).mpr ⟨i,t⟩)
  · intro subset
    apply suff_of_need M k block buy hv
    intro d j hn
    obtain ⟨i,t⟩ := ((M d).needed_iff _ (pass_mono _ _ _) (hq d) (hr d) j).mp hn
    exact subset ⟨d,j,i,rfl,t⟩

/-- No external oracle for attainable minima is assumed in the Euclidean theorem. -/
theorem exact_batch [FiniteDimensional ℝ E] [∀ d, Nontrivial (Cols d)]
    (k : ℕ) (block : ∀ d, Cols d → B)
    (hq : ∀ d i, (M d).q i ≠ 0) (hr : ∀ d j, 0 < (M d).r j) :
    ∃ v, floors M v ∧ ∀ buy, sufficient M k block buy ↔ required M k block v ⊆ buy := by
  obtain ⟨v,h⟩ := floors_exist M fun d j ↦ (hr d j).le
  exact ⟨v,h,fun buy ↦ least_iff M k block buy h hq hr⟩

end Ranking
end MaxSim
