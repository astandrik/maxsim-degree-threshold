import MaxSim.Degree

/-! The same public instance handles entire balls and two alternatives.
Any completion near the threshold induces a unique coloring. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m) (w : Wiring A)
local notation "M" => Fintype.card (Row A)
local notation "e" => eps M
local notation "g" => gap M

def two (b : Col A → Bool) (j : Col A) :=
  center A w j + (1/4:ℝ) • pole (b j)

theorem two_ok (b : Col A → Bool) : (model A w).feasible (two A w b) := by
  intro j
  change ‖center A w j + _ - center A w j‖ ≤ (1/4:ℝ)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,pole_length]
  norm_num

variable [NeZero m]

theorem yes {b : Col A → Bool} (ok : legal A w b) :
    cutoff A + g/4 < (model A w).score (two A w b) := by
  have each (i : Row A) : curve e (param A i) - singleLoss e (param A i)/4 ≤
      (model A w).row (two A w b) i := by
    obtain ⟨j,h,s⟩ := ok i
    apply le_trans _ ((model A w).le_row _ i j)
    have a := (actual A w i j).1 h
    change ⟪query A i,center A w j⟫ + 1/4 * ‖query A i‖ = _ at a
    rw [unit] at a
    change _ ≤ ⟪query A i, center A w j + (1/4:ℝ) • pole (b j)⟫
    rw [inner_add_right,real_inner_smul_right,s]
    unfold query at a ⊢
    rw [proj,singleLoss]
    linarith
  have h := sum_le_sum (s:=univ) (fun i _ ↦ each i)
  rw [sum_sub_distrib,← sum_div] at h
  change ideal (param A) - drift (param A)/4 ≤ (model A w).score _ at h
  unfold cutoff
  linarith [(budget _ (inside A)).1,(drift_bounds _ (inside A)).2,(g_range (size_pos A)).1]

def wins (X : Col A → Space) (i : Row A) (j : Col A) : Prop :=
  (model A w).row X i = ⟪query A i,X j⟫

variable {X : Col A → Space} (hx : (model A w).feasible X)
  (hi : cutoff A - gap (Fintype.card (Row A))/4 ≤ (model A w).score X)

include hx hi in
theorem near (i : Row A) (j : Col A) (q : wins A w X i j) :
    j ∈ members A w i ∧ 1/4 - g < ⟪query A i,X j - center A w j⟫ := by
  have h := single_le_sum (s:=univ) (f:=fun a ↦ (model A w).rowHi a - (model A w).row X a)
    (fun l _ ↦ sub_nonneg.mpr ((model A w).row_le_hi hx l)) (mem_univ i)
  rw [sum_sub_distrib,best] at h
  change _ ≤ (model A w).totalHi - (model A w).score X at h
  rw [total] at h
  unfold cutoff at hi
  have lb : curve e (param A i) - g < (model A w).row X i := by
    linarith [(budget _ (inside A)).2,(g_range (size_pos A)).1]
  unfold wins at q
  rw [q] at lb
  have keep : j ∈ members A w i := by
    by_contra d
    exact lb.not_ge (((model A w).le_upper hx i j).trans ((actual A w i j).2 d))
  refine ⟨keep,?_⟩
  have a := (actual A w i j).1 keep
  change ⟪query A i,center A w j⟫ + 1/4 * ‖query A i‖ = _ at a
  rw [unit] at a
  rw [inner_sub_right]
  linarith

include hx hi in
theorem compatible (i k : Row A) (j : Col A)
    (a : wins A w X i j) (b : wins A w X k j) : sign A i = sign A k := by
  by_contra h
  have p := mixed h (close (size_pos A) (inside A i)) (close (size_pos A) (inside A k))
  have z := (le_abs_self _).trans (abs_real_inner_le_norm
    (query A i + query A k) (X j-center A w j))
  have bound : ‖query A i + query A k‖ * ‖X j-center A w j‖ ≤ 8/5*(1/4:ℝ) :=
    mul_le_mul p (hx j) (norm_nonneg _) (by norm_num)
  rw [inner_add_left] at z
  linarith [(near A w hx hi i j a).2,(near A w hx hi k j b).2,(g_range (size_pos A)).2]

include hx hi in
theorem induced : ∃ b, legal A w b ∧
    ∀ i j, wins A w X i j → b j = sign A i := by
  classical
  let b (j : Col A) := decide (∃ i, sign A i = true ∧ wins A w X i j)
  have works (i : Row A) (j : Col A) (z : wins A w X i j) : b j = sign A i := by
    cases h : sign A i
    · apply decide_eq_false
      rintro ⟨k,y,q⟩
      exact Bool.false_ne_true (h.symm.trans ((compatible A w hx hi i k j z q).trans y))
    · exact decide_eq_true ⟨i,h,z⟩
  refine ⟨b,?_,works⟩
  intro i
  obtain ⟨j,v⟩ := (model A w).row_winner X i
  exact ⟨j,(near A w hx hi i j v).1,works i j v⟩

include hx hi in
theorem needed (p : Col A) : ∃ i, wins A w X i p := by
  classical
  obtain ⟨b,f,c⟩ := induced A w hx hi
  by_contra skip
  let b' (j : Col A) := if j = p then !(b j) else b j
  have same (j : Col A) (ne : j ≠ p) : b j = b' j := by simp [b',ne]
  have ok : legal A w b' := by
    intro i
    obtain ⟨j,h⟩ := (model A w).row_winner X i
    have jp : j ≠ p := by
      intro z
      subst j
      exact skip ⟨i,h⟩
    exact ⟨j,(near A w hx hi i j h).1,(same j jp).symm.trans (c i j h)⟩
  have bad := isolated p f ok same
  simp [b'] at bad

include hx in
theorem reset (p : Col A) (h : X p = center A w p) :
    (model A w).score X < cutoff A - g/4 := by
  by_contra! h'
  obtain ⟨i,v⟩ := needed A w hx h' p
  have l := (near A w hx h' i p v).2
  rw [h,sub_self,inner_zero_right] at l
  linarith [(g_range (size_pos A)).2]

include hx in
theorem no (h : ¬SAT.satisfiable A) :
    (model A w).score X < cutoff A - g/4 := by
  by_contra! h'
  obtain ⟨b,ok,_⟩ := induced A w hx h'
  exact h ((existence A w).mp ⟨b,ok⟩)

end MaxSim.Four
