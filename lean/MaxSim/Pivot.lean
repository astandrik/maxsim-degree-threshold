import MaxSim.Setup

/-! Single-column sensitivity for the answer with scores. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Model
variable [Fintype I] [Fintype J] [Nonempty J]
variable (M : Model I J E) (win : ℝ → Prop)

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

theorem interior {q c : E} {r b : ℝ} (hq : q ≠ 0) (hr : 0 < r)
    (hb : b < ⟪q, c⟫ + r * ‖q‖) :
    ∃ y, ‖y - c‖ < r ∧ b < ⟪q, y⟫ := by
  have pos := norm_pos_iff.mpr hq
  have bound : max 0 ((b - ⟪q,c⟫) / ‖q‖) < r :=
    max_lt hr ((div_lt_iff₀ pos).mpr (by linarith))
  obtain ⟨s, hs, hsr⟩ := exists_between bound
  obtain ⟨s0,ss⟩ := max_lt_iff.mp hs
  refine ⟨tip c s q, (tip_in c s0.le q).trans_lt hsr, ?_⟩
  rw [tip_eq]
  linarith [(div_lt_iff₀ pos).mp ss]

/-- Move a point in the open ball a little farther from a rival. -/
theorem shift {y c : E} {r : ℝ} (hy : ‖y - c‖ < r) (v : E) :
    ∃ z, ‖z - c‖ ≤ r ∧ ∀ q : E, ⟪q,v⟫ ≤ ⟪q,y⟫ →
      ⟪q,y⟫ ≤ ⟪q,z⟫ ∧ (⟪q,v⟫ < ⟪q,y⟫ → ⟪q,y⟫ < ⟪q,z⟫) := by
  let a := (r - ‖y - c‖) / (‖y - v‖ + 1)
  have ha : 0 < a := div_pos (sub_pos.mpr hy) (by positivity)
  refine ⟨y + a • (y - v), ?_, ?_⟩
  · rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hh : a * (‖y - v‖ + 1) = r - ‖y - c‖ :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith
  · intro q h
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    exact ⟨le_add_of_nonneg_right (mul_nonneg ha.le (sub_nonneg.mpr h)),
      fun lt ↦ lt_add_of_pos_right _ (mul_pos ha (sub_pos.mpr lt))⟩

/-- Non-constant exposure when one row has room. Other directions may even cancel. -/
theorem room_needed [Nontrivial J] (hwin : Monotone win)
    {X : J → E} {i : I} {j : J}
    (hq : M.q i ≠ 0) (hr : 0 < M.r j) (hx : M.feasible X) (pass : win (M.score X))
    (h : M.room X i j) : M.needed win j := by
  classical
  obtain ⟨p, hp⟩ := exists_ne j
  have ne : (univ.erase j).Nonempty := ⟨p, mem_erase.mpr ⟨hp, mem_univ _⟩⟩
  obtain ⟨a, ha, best⟩ := exists_max_image _ (fun k ↦ ⟪M.q i, X k⟫) ne
  have haj := (mem_erase.mp ha).1
  obtain ⟨y, hy, gy⟩ := interior hq hr (h a haj)
  obtain ⟨z, hz, improves⟩ := shift hy (X a)
  let Y := Function.update X j y
  let Z := Function.update X j z
  have yj : Y j = y := by simp [Y]
  have zj : Z j = z := by simp [Z]
  have ye : ∀ k, k ≠ j → Y k = X k := fun k hk ↦ Function.update_of_ne hk _ _
  have ze : ∀ k, k ≠ j → Z k = X k := fun k hk ↦ Function.update_of_ne hk _ _
  have fy : M.feasible Y := by
    intro k
    by_cases e : k = j
    · simpa [e, yj] using hy.le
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

/-- Equality at two supporting directions forces positive collinearity.
The cross products avoid dividing by the length of an aggregate. -/
theorem aligned {q v : E} (he : ⟪q,v⟫ = ‖q‖ * ‖v‖) :
    ‖q‖ • v = ‖v‖ • q := by
  have h : ‖‖q‖ • v - ‖v‖ • q‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_norm, abs_norm, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      he]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

/-- At a tied cap either a whole fibre can move to the new point or a strictly
sub-cap point can take over the fibre. -/
theorem transfer {q x c w : E} {r : ℝ} (hr : 0 < r) (hq : q ≠ 0)
    (hx : ‖x - c‖ ≤ r) (hw : ⟪q,w⟫ = ⟪q,c⟫ + r * ‖q‖) (v : E) :
    ⟪v,x⟫ ≤ ⟪v,w⟫ ∨
      ∃ z, ‖z - c‖ ≤ r ∧ ⟪q,z⟫ < ⟪q,w⟫ ∧ ⟪v,x⟫ ≤ ⟪v,z⟫ := by
  by_cases nz : v = 0
  · left
    simp [nz]
  have nv := norm_pos_iff.mpr nz
  have nq := norm_pos_iff.mpr hq
  rcases lt_or_ge ⟪q,tip c r v⟫ ⟪q,w⟫ with h | h
  · right
    refine ⟨_,tip_in c hr.le v,h,?_⟩
    rw [tip_eq]
    exact inner_cap hx
  left
  rw [hw, tip, inner_add_right, real_inner_smul_right] at h
  have ge : ‖q‖ * ‖v‖ ≤ ⟪q,v⟫ := by
    apply le_of_mul_le_mul_left _ hr
    have h₁ : r * ‖q‖ ≤ (r / ‖v‖) * ⟪q,v⟫ := by linarith
    rw [div_mul_eq_mul_div] at h₁
    simpa [mul_assoc] using (le_div_iff₀ nv).mp h₁
  have e := aligned (le_antisymm ((le_abs_self _).trans (abs_real_inner_le_norm q v)) ge)
  apply le_of_mul_le_mul_left _ nq
  rw [← real_inner_smul_left, ← real_inner_smul_left, e, real_inner_smul_left,
    real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hw ▸ inner_cap hx : ⟪q,x⟫ ≤ ⟪q,w⟫) nv.le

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
    (hq : ∀ i, M.q i ≠ 0) {X : J → E} {j : J} (hr : 0 < M.r j)
    (hx : M.feasible X) (pass : win (M.score X)) (hn : ¬M.needed win j) (i : I) :
    ∃ p, p ≠ j ∧ M.row X i = ⟪M.q i, X p⟫ := by
  have no : ¬ M.room X i j := fun h ↦ hn (M.room_needed win hwin (hq i) hr hx pass h)
  unfold room at no
  push Not at no
  obtain ⟨p,hp,ge⟩ := no
  obtain ⟨a,ha⟩ := M.row_winner X i
  by_cases e : a = j
  · rw [e] at ha
    exact ⟨p,hp,le_antisymm (ha.trans_le ((M.le_upper hx i j).trans ge)) (M.le_row X i p)⟩
  · exact ⟨a,e,ha⟩

theorem move_fibres [Nontrivial J] (hwin : Monotone win)
    (hq : ∀ i, M.q i ≠ 0) (hr : ∀ j, 0 < M.r j) (i : I) (j : J)
    (hit : M.prefixTest win i (M.upper i j)) : M.needed win j := by
  classical
  obtain ⟨X,hx,pass,cap⟩ := hit
  by_contra hn
  choose f hfj hf using M.choose_other win hwin hq (hr j) hx pass hn
  let v := fun p ↦ ∑ l ∈ univ.filter (fun l ↦ f l = p), M.q l
  let w := tip (M.c j) (M.r j) (M.q i)
  have hw : ⟪M.q i,w⟫ = M.upper i j := tip_eq _ _ _
  have plan (p : J) : ∃ z : E, ‖z - M.c p‖ ≤ M.r p ∧ (p = j → z = w) ∧
      (p ≠ j → ⟪M.q i,z⟫ < M.upper i j) ∧
      (⟪v p,X p⟫ ≤ ⟪v p,z⟫ ∨ ⟪v p,X p⟫ ≤ ⟪v p,w⟫) := by
    by_cases e : p = j
    · subst p
      have vj : v j = 0 := by simp [v,hfj]
      exact ⟨w,tip_in _ (hr j).le _,fun _ ↦ rfl,fun h ↦ False.elim (h rfl),by simp [vj]⟩
    by_cases h : ⟪M.q i,X p⟫ < M.upper i j
    · exact ⟨_,hx p,fun h ↦ (e h).elim,fun _ ↦ h,Or.inl le_rfl⟩
    have tie : M.upper i j = M.upper i p :=
      le_antisymm ((not_lt.mp h).trans (M.le_upper hx i p))
        (le_of_not_gt fun hh ↦ h (cap p hh))
    rcases transfer (hr p) (hq i) (hx p) (w := w) (hw.trans tie) (v p) with g|⟨z,hz,b,g⟩
    · have lt : ⟪M.q i,M.c p⟫ < M.upper i j := by
        rw [tie,upper]
        exact lt_add_of_pos_right _ (mul_pos (hr p) (norm_pos_iff.mpr (hq i)))
      exact ⟨_, by simpa using (hr p).le, fun h ↦ (e h).elim, fun _ ↦ lt, Or.inr g⟩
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
  exact hn (M.room_needed win hwin (hq i) (hr j) fy (hwin inc pass) roomY)

/-- Exact test for a required column, including ties of upper endpoints. -/
theorem needed_iff [Nontrivial J] (hwin : Monotone win)
    (hq : ∀ i, M.q i ≠ 0) (hr : ∀ j, 0 < M.r j) (j : J) :
    M.needed win j ↔ ∃ i, M.prefixTest win i (M.upper i j) := by
  constructor
  · intro h
    obtain ⟨X,i,hx,pass,room⟩ := M.needed_room win h
    refine ⟨i,X,hx,pass,fun p hp ↦ room p ?_⟩
    exact fun eq ↦ hp.ne (congrArg (M.upper i) eq.symm)
  · rintro ⟨i,h⟩
    exact M.move_fibres win hwin hq hr i j h

end Model
end MaxSim
