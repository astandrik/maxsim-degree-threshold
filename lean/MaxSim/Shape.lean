import MaxSim.Body

/-! Universal column predicates for compact convex bodies. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Body
theorem interior_strict (K : Body E) {q : E} (hq : q ≠ 0) {x : E}
    (hx : x ∈ interior K.dom) : ⟪q,x⟫ < K.high q := by
  obtain ⟨y,hy,inc⟩ := K.step hx (x-q)
  have lt : ⟪q,x-q⟫ < ⟪q,x⟫ := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    exact sub_lt_self _ (pow_pos (norm_pos_iff.mpr hq) 2)
  exact ((inc q lt.le).2 lt).trans_le (K.bound q hy)
end Body

/-- This model takes a whole uncertainty region for each document column. -/
structure Shape (I J E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  q : I → E
  dom : J → Body E

namespace Shape
variable (M : Shape I J E) (win : ℝ → Prop)

def feasible (X : J → E) := ∀ j, X j ∈ (M.dom j).dom

def upper (i : I) (j : J) := (M.dom j).high (M.q i)

theorem le_upper {X : J → E} (h : M.feasible X) (i : I) (j : J) :
    ⟪M.q i,X j⟫ ≤ M.upper i j := (M.dom j).bound _ (h j)

variable [Fintype I] [Fintype J] [Nonempty J]

def row (X : J → E) (i : I) : ℝ := univ.sup' univ_nonempty fun j ↦ ⟪M.q i,X j⟫

def score (X : J → E) : ℝ := ∑ i, M.row X i

omit [Fintype I] in
theorem le_row (X : J → E) (i : I) (j : J) : ⟪M.q i, X j⟫ ≤ M.row X i :=
  le_sup' (fun t ↦ ⟪M.q i, X t⟫) (mem_univ j)

omit [Fintype I] in
theorem row_winner (X : J → E) (i : I) : ∃ j, M.row X i = ⟪M.q i, X j⟫ := by
  obtain ⟨j, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := J)) (fun j ↦ ⟪M.q i, X j⟫)
  exact ⟨j, h⟩

/-- One can change a winning score (possibly losing membership) by moving just j. -/
def needed (j : J) : Prop :=
  ∃ X Y, M.feasible X ∧ M.feasible Y ∧ (∀ p, p ≠ j → X p = Y p) ∧
    win (M.score X) ∧ M.score Y < M.score X

/-- With all positions except j held fixed, j has room to become strictly best in one row. -/
def room (X : J → E) (i : I) (j : J) : Prop :=
  ∀ p, p ≠ j → ⟪M.q i, X p⟫ < M.upper i j

/-- Necessity gives a strict witness even if the score only reaches a tied threshold. -/
theorem needed_room {j : J} (hn : M.needed win j) :
    ∃ X i, M.feasible X ∧ win (M.score X) ∧ M.room X i j := by
  obtain ⟨X, Y, hx, _, same, pass, lt⟩ := hn
  obtain ⟨i, hi⟩ : ∃ i, M.row Y i < M.row X i := by
    by_contra! h
    exact lt.not_ge (sum_le_sum fun z _ ↦ h z)
  refine ⟨X, i, hx, pass, ?_⟩
  have rowle : M.row X i ≤ M.upper i j := by
    obtain ⟨p, hp⟩ := M.row_winner X i
    by_cases e : p = j
    · rw [hp, e]
      exact M.le_upper hx i j
    · rw [same p e] at hp
      exact False.elim (hi.not_ge (hp.trans_le (M.le_row Y i p)))
  intro p e
  rw [same p e]
  exact lt_of_le_of_lt (M.le_row Y i p) (hi.trans_le rowle)

/-- The winning world need not itself be either end of the strict variation. -/
theorem vary {X Y Z : J → E} {j : J} (hwin : Monotone win)
    (hx : M.feasible X) (hy : M.feasible Y) (hz : M.feasible Z)
    (a : ∀ p, p ≠ j → Y p = X p) (b : ∀ p, p ≠ j → Z p = X p)
    (pass : win (M.score X)) (lt : M.score Y < M.score Z) : M.needed win j := by
  rcases lt_or_ge (M.score Y) (M.score X) with h|h
  · exact ⟨X,Y,hx,hy,fun p hp ↦ (a p hp).symm,pass,h⟩
  · exact ⟨Z,Y,hz,hy,fun p hp ↦ (b p hp).trans (a p hp).symm,hwin (h.trans lt.le) pass,lt⟩

/-- Non-constant exposure when one row has room. Other directions may even cancel. -/
theorem room_needed [Nontrivial J] (hwin : Monotone win)
    {X : J → E} {i : I} {j : J}
    (hx : M.feasible X) (pass : win (M.score X))
    (h : M.room X i j) : M.needed win j := by
  classical
  obtain ⟨p, hp⟩ := exists_ne j
  have ne : (univ.erase j).Nonempty := ⟨p, mem_erase.mpr ⟨hp, mem_univ _⟩⟩
  obtain ⟨a, ha, best⟩ := exists_max_image _ (fun k ↦ ⟪M.q i, X k⟫) ne
  have haj := (mem_erase.mp ha).1
  obtain ⟨y, hy, gy⟩ := (M.dom j).interior_above (M.q i) (h a haj)
  obtain ⟨z, hz, improves⟩ := (M.dom j).step hy (X a)
  let Y := Function.update X j y
  let Z := Function.update X j z
  have yj : Y j = y := by simp [Y]
  have zj : Z j = z := by simp [Z]
  have ye : ∀ k, k ≠ j → Y k = X k := fun k hk ↦ Function.update_of_ne hk _ _
  have ze : ∀ k, k ≠ j → Z k = X k := fun k hk ↦ Function.update_of_ne hk _ _
  have fy : M.feasible Y := by
    intro k
    by_cases e : k = j
    · subst k; rw [yj]; exact interior_subset hy
    · rw [ye k e]
      exact hx k
  have fz : M.feasible Z := by
    intro k
    by_cases e : k = j
    · simpa [e, zj] using hz
    · rw [ze k e]
      exact hx k
  apply M.vary win hwin hx fy fz ye ze pass
  apply Finset.sum_lt_sum
  · intro l _
    obtain ⟨k, hk⟩ := M.row_winner Y l
    have hle := M.le_row Z l k
    rw [hk]
    by_cases e : k = j
    · have far := M.le_row Y l a
      rw [ye a haj, hk, e, yj] at far
      rw [e,zj] at hle
      rw [e,yj]
      exact (improves _ far).1.trans hle
    · rwa [ye k e, ← ze k e]
  · refine ⟨i, mem_univ _, ?_⟩
    have h₁ : M.row Y i ≤ ⟪M.q i, y⟫ := by
      obtain ⟨k,hk⟩ := M.row_winner Y i
      rw [hk]
      by_cases e : k = j
      · rw [e,yj]
      · rw [ye k e]
        exact (best k (mem_erase.mpr ⟨e,mem_univ _⟩)).trans gy.le
    have h₂ := M.le_row Z i j
    rw [zj] at h₂
    exact (h₁.trans_lt ((improves _ gy.le).2 gy)).trans_le h₂

/-- Exact endpoint convention. Only rivals whose upper endpoint is strictly larger
must satisfy a strict cap. -/
def prefixTest (i : I) (t : ℝ) : Prop :=
  ∃ X, M.feasible X ∧ win (M.score X) ∧
    ∀ p, t < M.upper i p → ⟪M.q i, X p⟫ < t

theorem prefix_mono (i : I) : Monotone (M.prefixTest win i) := by
  intro t t' h
  rintro ⟨X, hx, pass, cap⟩
  exact ⟨X,hx,pass,fun p hp ↦ (cap p (h.trans_lt hp)).trans_le h⟩

theorem choose_other [Nontrivial J] (hwin : Monotone win)
    {X : J → E} {j : J}
    (hx : M.feasible X) (pass : win (M.score X)) (hn : ¬M.needed win j) (i : I) :
    ∃ p, p ≠ j ∧ M.row X i = ⟪M.q i, X p⟫ := by
  have no : ¬ M.room X i j := fun h ↦ hn (M.room_needed win hwin hx pass h)
  unfold room at no
  push Not at no
  obtain ⟨p,hp,ge⟩ := no
  obtain ⟨a,ha⟩ := M.row_winner X i
  by_cases e : a = j
  · rw [e] at ha
    exact ⟨p,hp,le_antisymm (ha.trans_le ((M.le_upper hx i j).trans ge)) (M.le_row X i p)⟩
  · exact ⟨a,e,ha⟩

theorem move_fibres [Nontrivial J] (hwin : Monotone win)
    (hq : ∀ i, M.q i ≠ 0) (smooth : ∀ j, (M.dom j).smooth) (i : I) (j : J)
    (hit : M.prefixTest win i (M.upper i j)) : M.needed win j := by
  classical
  obtain ⟨X,hx,pass,cap⟩ := hit
  by_contra hn
  choose f hfj hf using M.choose_other win hwin hx pass hn
  let v := fun p ↦ ∑ l ∈ univ.filter (fun l ↦ f l = p), M.q l
  let w := (M.dom j).top (M.q i)
  have hw : ⟪M.q i,w⟫ = M.upper i j := rfl
  have plan (p : J) : ∃ z : E, z ∈ (M.dom p).dom ∧ (p = j → z = w) ∧
      (p ≠ j → ⟪M.q i,z⟫ < M.upper i j) ∧
      (⟪v p,X p⟫ ≤ ⟪v p,z⟫ ∨ ⟪v p,X p⟫ ≤ ⟪v p,w⟫) := by
    by_cases e : p = j
    · subst p
      have vj : v j = 0 := by simp [v,hfj]
      exact ⟨w,(M.dom j).top_mem _,fun _ ↦ rfl,fun h ↦ False.elim (h rfl),by simp [vj]⟩
    by_cases h : ⟪M.q i,X p⟫ < M.upper i j
    · exact ⟨_,hx p,fun h ↦ (e h).elim,fun _ ↦ h,Or.inl le_rfl⟩
    have tie : M.upper i j = M.upper i p :=
      le_antisymm ((not_lt.mp h).trans (M.le_upper hx i p))
        (le_of_not_gt fun hh ↦ h (cap p hh))
    rcases (M.dom p).transfer (smooth p) (hq i) (hx p) (w := w) (hw.trans tie) (v p) with
      g | ⟨z,hz,b,g⟩
    · obtain ⟨z,hz⟩ := (M.dom p).full
      have lt : ⟪M.q i,z⟫ < M.upper i j := by
        rw [tie]
        exact (M.dom p).interior_strict (hq i) hz
      exact ⟨z,interior_subset hz,fun h ↦ (e h).elim,fun _ ↦ lt,Or.inr g⟩
    · rw [hw] at b
      exact ⟨z,hz,fun h ↦ (e h).elim,fun _ ↦ b,Or.inl g⟩
  choose Y fy yj roomY pay using plan
  have inc : M.score X ≤ M.score Y := by
    unfold score
    rw [← sum_fiberwise univ f, ← sum_fiberwise univ f (M.row Y)]
    refine sum_le_sum fun p _ ↦ ?_
    have aux (z : J) : ⟪v p,Y z⟫ ≤ ∑ l ∈ univ.filter (fun l ↦ f l = p), M.row Y l := by
      simp only [v, sum_inner]
      exact sum_le_sum fun l _ ↦ M.le_row Y l z
    have before : ∑ l ∈ univ.filter (fun l ↦ f l = p), M.row X l = ⟪v p,X p⟫ := by
      simp only [v, sum_inner]
      refine sum_congr rfl fun l hl ↦ ?_
      rw [hf, (mem_filter.mp hl).2]
    rw [before]
    rcases pay p with z | z
    · exact z.trans (aux p)
    · rw [← yj j rfl] at z
      exact z.trans (aux j)
  exact hn (M.room_needed win hwin fy (hwin inc pass) roomY)

/-- Exact test for a required column, including ties of upper endpoints. -/
theorem smooth_iff [Nontrivial J] (hwin : Monotone win)
    (hq : ∀ i, M.q i ≠ 0) (smooth : ∀ j, (M.dom j).smooth) (j : J) :
    M.needed win j ↔ ∃ i, M.prefixTest win i (M.upper i j) := by
  constructor
  · intro h
    obtain ⟨X,i,hx,pass,room⟩ := M.needed_room win h
    refine ⟨i,X,hx,pass,fun p hp ↦ room p ?_⟩
    exact fun eq ↦ hp.ne (congrArg (M.upper i) eq.symm)
  · rintro ⟨i,h⟩
    exact M.move_fibres win hwin hq smooth i j h


/-- With a rejected tie, the passing world has slack. Move the tied columns
slightly into the interior simultaneously. No regularity of normal directions. -/
theorem strict_iff [Nontrivial J] (T : ℝ) (hq : ∀ i, M.q i ≠ 0) (j : J) :
    M.needed (T < ·) j ↔ ∃ i, M.prefixTest (T < ·) i (M.upper i j) := by
  classical
  constructor
  · intro h
    obtain ⟨X,i,hx,pass,room⟩ := M.needed_room (T < ·) h
    refine ⟨i,X,hx,pass,fun p hp ↦ room p ?_⟩
    exact fun eq ↦ hp.ne (congrArg (M.upper i) eq.symm)
  rintro ⟨i,X,hx,pass,cap⟩
  change T < M.score X at pass
  have init (p : J) : ⟪M.q i,X p⟫ ≤ M.upper i j := by
    rcases lt_or_ge (M.upper i j) (M.upper i p) with lt | ge
    · exact (cap p lt).le
    · exact (M.le_upper hx i p).trans ge
  have pick (p : J) : ∃ y ∈ (M.dom p).dom, ⟪M.q i,y⟫ < M.upper i j := by
    rcases lt_or_ge (M.upper i j) (M.upper i p) with lt|ge
    · exact ⟨_,hx p,cap p lt⟩
    obtain ⟨z,hz⟩ := (M.dom p).full
    exact ⟨z,interior_subset hz,((M.dom p).interior_strict (hq i) hz).trans_le ge⟩
  choose Y hy below using pick
  choose f hf using M.row_winner X
  let b := ∑ l, ⟪M.q l,Y (f l)⟫
  let D := |M.score X-b| + 1
  have pos : 0 < D := by unfold D; positivity
  obtain ⟨s,hs,hs'⟩ := exists_between
    (lt_min (show (0:ℝ)<1 by norm_num) (div_pos (sub_pos.mpr pass) pos))
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp hs'
  let Z := fun p ↦ s • Y p + (1-s) • X p
  have hz : M.feasible Z :=
    fun p ↦ (M.dom p).convex (hy p) (hx p) hs.le (sub_nonneg.mpr s₁.le) (by ring)
  have room' : M.room Z i j := by
    intro p _
    dsimp only [Z]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    nlinarith [below p,init p]
  have old : (∑ l, ⟪M.q l,X (f l)⟫) = M.score X :=
    sum_congr rfl fun l _ ↦ (hf l).symm
  have lb : s*b+(1-s)*M.score X ≤ M.score Z := by
    unfold b
    rw [← old,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    have z := M.le_row Z l (f l)
    simpa only [Z,inner_add_right,real_inner_smul_right] using z
  have le : M.score X - b ≤ D := by unfold D; linarith [le_abs_self (M.score X-b)]
  have keep : T < M.score Z := by
    nlinarith [(lt_div_iff₀ pos).mp s₂,mul_le_mul_of_nonneg_left le hs.le]
  exact M.room_needed (T < ·) (fun _ _ a c ↦ lt_of_lt_of_le c a) hz keep room'

end Shape
end MaxSim
