import MaxSim.FiveCode

/-! Two rational shifts of the five-dimensional centers suffice. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.SAT MaxSim.Cubic
variable {n m : ℕ} (A : CNF n m)

def atSign (p : C n m) (s : Bool) (t : ℝ) := centre A p + (t/4) • polar s

def world (b : C n m → Bool) (t : ℝ) := fun p ↦ atSign A p (b p) t

theorem allowed (b : C n m → Bool) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (instance5 A).feasible (world A b t) := by
  intro j
  change ‖centre A j + (t/4) • _ - centre A j‖ ≤ (1/4:ℝ)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),polar_norm]
  linarith

theorem sign_project (i : R n m) (s : Bool) :
    ⟪Q i,polar s⟫ = if s = shade i then north n m else -north n m := by
  split
  · rename_i h
    rw [h,Q,pole_proj]
  · rename_i h
    have t : ⟪Q i,polar s + polar (shade i)⟫ = 0 := by rw [opposite h,inner_zero_right]
    rw [inner_add_right,Q,pole_proj] at t
    unfold Q
    linarith

theorem correct_dir (i : R n m) (p : C n m) (t : ℝ) :
    ⟪Q i,atSign A p (shade i) t⟫ = ⟪Q i,centre A p⟫ + t/4*north n m := by
  rw [atSign,inner_add_right,real_inner_smul_right,sign_project,ite_eq_left rfl]

theorem upper_dir (i : R n m) (p : C n m) (s : Bool) {t : ℝ} (lo : 0 ≤ t) :
    ⟪Q i,atSign A p s t⟫ ≤ ⟪Q i,centre A p⟫ + t/4*north n m := by
  rw [atSign,inner_add_right,real_inner_smul_right,sign_project]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · exact le_rfl
  · linarith [north_pos n m]

theorem low_dir (i : R n m) (p : C n m) (s : Bool)
    (wrong : hit3 A i p → s ≠ shade i) :
    ⟪Q i,atSign A p s 1⟫ ≤ width n m/16 + north n m/4 - loss n m := by
  by_cases h : hit3 A i p
  · rw [atSign,inner_add_right,real_inner_smul_right,sign_project,ite_eq_right (wrong h),
      (geom A i p).1 h]
    linarith [(loss_bounds n m).2,north_bound n m]
  · linarith [(geom A i p).2 h,upper_dir A i p s (by norm_num : (0:ℝ) ≤ 1)]

theorem at_most (i : R n m) (p : C n m) (s : Bool) {t : ℝ} (lo : 0 ≤ t) :
    ⟪Q i,atSign A p s t⟫ ≤ width n m/16 + t/4*north n m := by
  apply (upper_dir A i p s lo).trans
  apply add_le_add_left
  by_cases h : hit3 A i p
  · exact ((geom A i p).1 h).le
  · linarith [(geom A i p).2 h,(loss_bounds n m).1]

theorem world_score {b : C n m → Bool} (ok : solves A b) {t : ℝ} (lo : 0 ≤ t) :
    (instance5 A).score (world A b t) =
      (size n m:ℝ)*(width n m/16 + t/4*north n m) := by
  have eq (i : R n m) :
      (instance5 A).row (world A b t) i = width n m/16 + t/4*north n m := by
    apply le_antisymm
    · apply sup'_le
      exact fun j _ ↦ at_most A i j (b j) lo
    obtain ⟨j,h,q⟩ := ok i
    apply le_trans _ ((instance5 A).le_row _ i j)
    change _ ≤ ⟪Q i,atSign A j (b j) t⟫
    rw [q,correct_dir,(geom A i j).1 h]
  simp only [Model.score,eq,sum_const,card_univ,nsmul_eq_mul,size]

theorem peak (n m : ℕ) :
    (size n m:ℝ)*(width n m/16 + north n m/4) =
      threshold n m + 15*loss n m/32 := by
  unfold threshold top
  linarith [loss_scale n m]

theorem illegal {b : C n m → Bool} (no : ¬solves A b) :
    (instance5 A).score (world A b 1) ≤ threshold n m - 17*loss n m/32 := by
  unfold solves at no
  push Not at no
  obtain ⟨i,q⟩ := no
  let W₀ := width n m/16 + north n m/4
  have one (k : R n m) : (instance5 A).row (world A b 1) k ≤ W₀ := by
    apply sup'_le
    intro j _
    change ⟪Q k,atSign A j (b j) 1⟫ ≤ W₀
    dsimp only [W₀]
    linarith [at_most A k j (b j) (by norm_num : (0:ℝ) ≤ 1)]
  have low : (instance5 A).row (world A b 1) i ≤ W₀ - loss n m := by
    apply sup'_le
    exact fun j _ ↦ low_dir A i j (b j) (q j)
  have d := single_le_sum (s:=univ)
    (f:=fun k ↦ W₀ - (instance5 A).row (world A b 1) k)
    (fun k _ ↦ sub_nonneg.mpr (one k)) (mem_univ i)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at d
  change W₀ - _ ≤ (size n m:ℝ)*W₀ - (instance5 A).score (world A b 1) at d
  have h : (size n m:ℝ)*W₀ = threshold n m + 15*loss n m/32 := peak n m
  linarith

theorem discrete (b : C n m → Bool) :
    threshold n m ≤ (instance5 A).score (world A b 1) ↔ solves A b := by
  constructor
  · intro h; by_contra w
    linarith [illegal A w,(loss_bounds n m).1]
  · intro h
    rw [world_score A h (by norm_num)]
    linarith [peak n m,(loss_bounds n m).1]

end MaxSim.Tracks
