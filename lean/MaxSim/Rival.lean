import MaxSim.Five

/-! A single bounded rational rival with exactly the numerical threshold. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.Cubic MaxSim.SAT
variable {n m : ℕ} (A : CNF n m)

/-- Two opposite signs per anchor pair, with one extra positive filler per old column. -/
def surplus (n m : ℕ) := 2*(n+1)*(m+1) + m

theorem balance : (∑ i : R n m, Frame.sg (shade i)) = (surplus n m:ℝ) := by
  have x : (∑ j : Col n m, Frame.sg (shade (Sum.inl (Sum.inl j) : R n m))) = 0 := by
    simp [Col,Fintype.sum_prod_type,shade,SAT.sign,Frame.sg]
  have y : (∑ j : C n m, Frame.sg (shade (Sum.inr j : R n m))) =
      (Fintype.card (Col n m):ℝ) := by
    rw [Fintype.sum_prod_type]
    have z' (a : Col n m) :
        (∑ k : Fin 3, Frame.sg (shade (Sum.inr (a,k) : R n m))) = 1 := by
      norm_num [Fin.sum_univ_succ,shade,Frame.sg]
    simp [z']
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,x,y]
  simp [shade,SAT.sign,Frame.sg,Col,Fintype.card_prod,surplus]
  ring

def length (n m : ℕ) : ℝ := threshold n m / (north n m * surplus n m)

def opponent (n m : ℕ) : W := mk5 (length n m) 0 0 0 0

theorem sur_pos (n m : ℕ) : 0 < (surplus n m:ℝ) := by
  unfold surplus; positivity

theorem north_pos (n m : ℕ) : 0 < north n m := by linarith [north_bound n m]

theorem score_rival :
    (∑ i : R n m, ⟪Q i,opponent n m⟫) = threshold n m := by
  have e (i : R n m) : ⟪Q i,opponent n m⟫ =
      Frame.sg (shade i) * (north n m * length n m) := by
    unfold Q pole opponent swap
    split <;> rw [dot5] <;> ring
  simp only [e,← sum_mul,balance]
  unfold length
  have a := north_pos n m
  have b := sur_pos n m
  field_simp

theorem gap_pos (n m : ℕ) : 0 < threshold n m := by
  have h : (1:ℝ) ≤ size n m := by exact_mod_cast Fintype.card_pos (α:=R n m)
  unfold threshold top
  nlinarith [(loss_bounds n m).2,wpos n m]

theorem small_shift (n m : ℕ) : (size n m:ℝ) * width n m ≤ 1/512 := by
  have h : (1:ℝ) ≤ size n m := by exact_mod_cast Fintype.card_pos (α:=R n m)
  have z : 0 < (size n m:ℝ) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left (width_bounds n m).2 z.le)
  unfold eta
  field_simp
  nlinarith [one_le_pow₀ h (n:=2)]

theorem surplus_balance (n m : ℕ) :
    4 * surplus n m = size n m + 3*m := by
  unfold size surplus
  rw [card_r]
  ring

theorem length_le (hm : 0 < m) : length n m ≤ 1 := by
  have y := sur_pos n m
  have p := north_pos n m
  have sur : (4:ℝ) * surplus n m = size n m + 3 * (m:ℝ) := by
    exact_mod_cast surplus_balance n m
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have w : (1-north n m)*(size n m:ℝ) ≤ 1/8 := by
    have d := loss_scale n m
    linarith [(loss_bounds n m).2]
  unfold length threshold top
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [congrArg (fun v ↦ (north n m)*v) sur, mul_le_mul_of_nonneg_left h p.le,
    north_bound n m,w,small_shift n m,(loss_bounds n m).1]

theorem norm_rival (hm : 0 < m) : ‖opponent n m‖ ≤ 1 := by
  have p : 0 < length n m := div_pos (gap_pos _ _) (mul_pos (north_pos _ _) (sur_pos _ _))
  have le := length_le (n:=n) hm
  have s : ‖opponent n m‖^2 = length n m ^2 := by
    rw [← real_inner_self_eq_norm_sq,opponent,dot5]
    ring
  nlinarith

/-- Choosing one endpoint of the target gap changes no bit on the constructed
YES and NO cases. Opponent's ID wins exact ties. -/
def knows (read : Set (C n m)) : Prop :=
  ∀ X Y, (instance5 A).feasible X → (instance5 A).feasible Y →
    (∀ j ∈ read, X j = Y j) →
    (threshold n m < (instance5 A).score X ↔ threshold n m < (instance5 A).score Y)

theorem all_needed (read : Set (C n m)) : knows A read ↔
    (satisfiable A → read = Set.univ) := by
  have g := (loss_bounds n m).1
  constructor
  · intro h sat
    obtain ⟨X,hx,win⟩ := yes A sat
    apply Set.eq_univ_of_forall
    intro j
    by_contra miss
    let Y := Function.update X j (centre A j)
    have yj : Y j = centre A j := by simp [Y]
    have ye (p) (e : p ≠ j) : Y p = X p := Function.update_of_ne e _ _
    have hy : (instance5 A).feasible Y := by
      intro p
      by_cases e : p = j
      · subst p
        change ‖Y j - centre A j‖ ≤ 1/4
        rw [yj,sub_self,norm_zero]
        norm_num
      · rw [ye p e]
        exact hx p
    have same : ∀ p ∈ read, X p = Y p :=
      fun p hp ↦ (ye p (by rintro rfl;contradiction)).symm
    have pass := (h X Y hx hy same).mp (by linarith)
    linarith [reset A hy j yj]
  · intro h X Y hx hy same
    by_cases sat : satisfiable A
    · have e := funext (fun p ↦ same p (by rw [h sat]; trivial))
      rw [e]
    · exact iff_of_false (by linarith [no A sat hx]) (by linarith [no A sat hy])

theorem necessary (j : C n m) :
    (instance5 A).needed (threshold n m < ·) j ↔ satisfiable A := by
  have g := (loss_bounds n m).1
  constructor
  · rintro ⟨X,_,hx,_,_,win,_⟩
    exact implies_sat A hx (by linarith)
  · intro sat
    obtain ⟨X,hx,win⟩ := yes A sat
    let Y := Function.update X j (centre A j)
    have yj : Y j = centre A j := by simp [Y]
    have ye (p) (e : p ≠ j) : Y p = X p := Function.update_of_ne e _ _
    have hy : (instance5 A).feasible Y := by
      intro p
      by_cases e : p = j
      · subst p
        change ‖Y j - centre A j‖ ≤ 1/4
        rw [yj,sub_self,norm_zero]
        norm_num
      · rw [ye p e]
        exact hx p
    exact ⟨X,Y,hx,hy,fun p hp ↦ (ye p hp).symm,by linarith,
      by linarith [reset A hy j yj]⟩

theorem prefix_sat (j : C n m) :
    (∃ i, (instance5 A).prefixTest (threshold n m < ·) i ((instance5 A).upper i j))
       ↔ satisfiable A := by
  have q (i : R n m) : (instance5 A).q i ≠ 0 := by
    exact norm_ne_zero_iff.mp ((norm_q i).trans_ne one_ne_zero)
  have r (p : C n m) : 0 < (instance5 A).r p := by
    change (0:ℝ) < 1/4
    norm_num
  let h : Monotone (threshold n m < ·) := fun _ _ le gt ↦ lt_of_lt_of_le gt le
  exact ((instance5 A).needed_iff _ h q r j).symm.trans (necessary A j)

end MaxSim.Tracks
