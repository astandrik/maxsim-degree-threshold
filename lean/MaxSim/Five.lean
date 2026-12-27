import MaxSim.Circle

/-! Hard MaxSim instances on two tracks, common radius 1/4. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.SAT MaxSim.Cubic
variable {n m : ℕ} (A : CNF n m)

def centre (j : C n m) : W :=
  let t := pair A j
  centre5 (lane t.1) (z t.1) (z t.2.1) (z t.2.2)

def Q (i : R n m) := pole (north n m) (width n m) (shade i) (lane i) (z i)

def instance5 : Model (R n m) (C n m) W where
  q := Q
  c := centre A
  r _ := 1/4

theorem norm_q (i : R n m) : ‖Q i‖ = 1 := pole_norm (hemisphere n m) _ _ _

theorem norm_c (j : C n m) : ‖centre A j‖ ≤ 1/4 :=
  centre5_norm _ (in_grid _) (in_grid _) (in_grid _)

theorem geom (i : R n m) (j : C n m) :
    (hit3 A i j → ⟪Q i,centre A j⟫ = width n m/16) ∧
    (¬hit3 A i j → ⟪Q i,centre A j⟫ ≤ width n m/16 - loss n m) := by
  obtain ⟨a,b,c,e⟩ := show ∃ a b c, pair A j = (a,b,c) from
    ⟨(pair A j).1,(pair A j).2.1,(pair A j).2.2,rfl⟩
  have g := pair_graph A i j
  have s := pair_structure A j
  unfold centre Q
  rw [e] at g s ⊢
  dsimp only at g s ⊢
  obtain ⟨ab,bc,adj⟩ := s
  have ep := wpos n m
  by_cases l : lane i = lane a
  · rw [l,same_lane]
    constructor
    · intro h
      have eq : i = a ∨ i = b := by
        rcases g.mp h with u|u|u
        · exact Or.inl u
        · exact Or.inr u
        · subst i; exact (bc ((l.trans ab).symm)).elim
      rw [circle_on eq,mul_one]
    · intro h
      have ne := mt g.mpr h
      have ax := circle_off (i:=i) (a:=a) (b:=b) (.inr adj) l (l.trans ab)
        (fun y ↦ ne (.inl y)) (fun y ↦ ne (.inr (.inl y)))
      unfold loss
      linarith only [mul_le_mul_of_nonneg_left ax ep.le]
  · rw [other_lane _ _ _ l]
    constructor
    · intro h
      have eq : i = c := by
        rcases g.mp h with u|u|u
        · exact (l (congrArg lane u)).elim
        · exact (l ((congrArg lane u).trans ab.symm)).elim
        · exact u
      rw [eq,circle_on (i:=c) (a:=c) (b:=c) (.inl rfl),mul_one]
    · intro h
      have ic : i ≠ c := fun y ↦ h (g.mpr (.inr (.inr y)))
      have h' : lane i = lane c := by
        cases hi : lane i <;> cases ha : lane a <;> cases hc : lane c <;>
          simp_all
      have ax := circle_off (i:=i) (a:=c) (b:=c) (.inl rfl) h' h' ic ic
      unfold loss
      linarith only [mul_le_mul_of_nonneg_left ax ep.le]

theorem upper_hit {i : R n m} {j : C n m} (h : hit3 A i j) :
    (instance5 A).upper i j = top n m := by
  change ⟪Q i,centre A j⟫ + 1/4*‖Q i‖ = _
  rw [(geom A i j).1 h,norm_q,top]
  ring

theorem upper_miss {i : R n m} {j : C n m} (h : ¬hit3 A i j) :
    (instance5 A).upper i j ≤ top n m - loss n m := by
  change ⟪Q i,centre A j⟫ + 1/4*‖Q i‖ ≤ _
  rw [norm_q,top]
  linarith [(geom A i j).2 h]

theorem row_max (i : R n m) : (instance5 A).rowHi i = top n m := by
  obtain ⟨j,h⟩ := has_link A i
  apply le_antisymm
  · apply sup'_le
    intro p _
    by_cases g : hit3 A i p
    · exact (upper_hit A g).le
    · exact (upper_miss A g).trans (sub_le_self _ (loss_bounds n m).1.le)
  · exact (upper_hit A ((link3 _ _ _).mp h)).symm.trans_le
      ((instance5 A).le_high _ _)

theorem hi_total : (instance5 A).totalHi = size n m * top n m := by
  unfold Model.totalHi
  simp only [row_max,sum_const,card_univ,nsmul_eq_mul,size]

theorem screen (i : R n m) (j : C n m) :
    (instance5 A).edge (threshold n m) i j ↔ hit3 A i j := by
  rw [Model.edge,hi_total,row_max,threshold]
  constructor
  · intro p; by_contra h
    linarith [upper_miss A h,(loss_bounds n m).1]
  · intro h
    linarith [upper_hit A h,(loss_bounds n m).1]

theorem degree (j : C n m) :
    #((instance5 A).neighbours (threshold n m) j) = 3 := by
  have e : (instance5 A).neighbours (threshold n m) j =
      (gadget A).model.neighbours (Frame.barrier (R n m)) j := by
    ext i
    simp only [Model.mem_neighbours,screen,geometric]
  rw [e,three]

open scoped Classical in
theorem degree_row (i : R n m) :
    #(univ.filter fun j ↦ (instance5 A).edge (threshold n m) i j) ≤ 3 := by
  have e : (univ.filter fun j ↦ (instance5 A).edge (threshold n m) i j) =
      columns A i := by
    ext j
    simp [screen,columns_iff]
  rw [e];exact thin_rows A i

theorem near_pole (i : R n m) : ‖Q i - polar (shade i)‖ < 1/2 := by
  have e : ‖Q i - polar (shade i)‖ ^ 2 = 2-2*north n m := by
    rw [norm_sub_sq_real,norm_q,polar_norm]
    unfold Q
    rw [pole_proj]
    ring
  nlinarith [north_bound n m,norm_nonneg (Q i - polar (shade i))]

theorem incompatible {i k : R n m} (h : shade i ≠ shade k) :
    ‖Q i + Q k‖ < 1 := by
  have e : Q i + Q k = (Q i - polar (shade i)) + (Q k - polar (shade k)) := by
    rw [sub_add_sub_comm,opposite h,sub_zero]
  rw [e]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [near_pole i,near_pole k])

theorem yes (sat : satisfiable A) :
    ∃ X, (instance5 A).feasible X ∧
      threshold n m + loss n m/4 < (instance5 A).score X := by
  obtain ⟨b,hb⟩ := (sat_iff A).mpr sat
  let X := fun j ↦ centre A j + (1/4:ℝ) • polar (b j)
  refine ⟨X,?_,?_⟩
  · intro j
    change ‖centre A j + _ - centre A j‖ ≤ (1/4:ℝ)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,polar_norm]
    norm_num
  · have each (i : R n m) : top n m - (1-north n m)/4 ≤ (instance5 A).row X i := by
      obtain ⟨j,hj,g⟩ := hb i
      apply le_trans _ ((instance5 A).le_row X i j)
      change _ ≤ ⟪Q i,centre A j + (1/4:ℝ) • polar (b j)⟫
      rw [inner_add_right,real_inner_smul_right,g,(geom A i j).1 hj]
      unfold Q
      rw [pole_proj,top];ring_nf;exact le_rfl
    have h := sum_le_sum (s := univ) fun i _ ↦ each i
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    change (size n m : ℝ) * _ ≤ (instance5 A).score X at h
    unfold threshold
    linarith [loss_scale n m,(loss_bounds n m).1]

theorem near {X : C n m → W} (hx : (instance5 A).feasible X)
    (hi : threshold n m-loss n m/4 ≤ (instance5 A).score X) (i : R n m) (j : C n m)
    (w : (instance5 A).row X i = ⟪Q i,X j⟫) :
    hit3 A i j ∧ 1/4 - loss n m < ⟪Q i,X j - centre A j⟫ := by
  have d := single_le_sum (s := univ) (f := fun a ↦ top n m - (instance5 A).row X a)
    (fun l _ ↦ sub_nonneg.mpr (((instance5 A).row_le_hi hx l).trans_eq (row_max A l)))
    (mem_univ i)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,w] at d
  unfold Model.score threshold size at hi
  have lb : top n m-loss n m < ⟪Q i,X j⟫ := by
    linarith [(loss_bounds n m).1]
  have inc : hit3 A i j := by
    by_contra hn
    exact lb.not_ge (((instance5 A).le_upper hx i j).trans (upper_miss A hn))
  refine ⟨inc,?_⟩
  rw [inner_sub_right,(geom A i j).1 inc]
  unfold top at lb
  linarith

theorem monochrome {X : C n m → W} (hx : (instance5 A).feasible X)
    (hi : threshold n m-loss n m/4 ≤ (instance5 A).score X) (i k : R n m) (j : C n m)
    (w : (instance5 A).row X i = ⟪Q i,X j⟫)
    (y : (instance5 A).row X k = ⟪Q k,X j⟫) : shade i = shade k := by
  by_contra diff
  have cap := (le_abs_self _).trans (abs_real_inner_le_norm (Q i + Q k) (X j-centre A j))
  have bound : ‖Q i + Q k‖*‖X j-centre A j‖ ≤ 1*(1/4:ℝ) :=
    mul_le_mul (incompatible diff).le (hx j) (norm_nonneg _) zero_le_one
  rw [inner_add_left] at cap
  linarith [(near A hx hi i j w).2,(near A hx hi k j y).2,(loss_bounds n m).2]

theorem implies_sat {X : C n m → W} (hx : (instance5 A).feasible X)
    (hi : threshold n m-loss n m/4 ≤ (instance5 A).score X) : satisfiable A := by
  classical
  let b : C n m → Bool := fun j ↦ decide (∃ i, shade i = true ∧
    (instance5 A).row X i = ⟪Q i,X j⟫)
  apply (sat_iff A).mp
  refine ⟨b,?_⟩
  intro i
  obtain ⟨j,e⟩ := (instance5 A).row_winner X i
  refine ⟨j,(near A hx hi i j e).1,?_⟩
  cases g : shade i
  · apply decide_eq_false
    rintro ⟨k,t,f⟩
    exact Bool.false_ne_true (g.symm.trans ((monochrome A hx hi i k j e f).trans t))
  · exact decide_eq_true ⟨i,g,e⟩

theorem no (h : ¬satisfiable A) {X : C n m → W} (hx : (instance5 A).feasible X) :
    (instance5 A).score X < threshold n m-loss n m/4 :=
  lt_of_not_ge (fun high ↦ h (implies_sat A hx high))

theorem reset {X : C n m → W} (hx : (instance5 A).feasible X)
    (p : C n m) (hp : X p = centre A p) :
    (instance5 A).score X < threshold n m-loss n m/4 := by
  by_contra! hi
  choose f hf using fun j ↦ (instance5 A).row_winner X (anchor j)
  have recover (j : C n m) : resolve (f j) (shade (anchor j)) = j :=
    resolves A _ _ (near A hx hi (anchor j) (f j) (hf j)).1
  have inj : Function.Injective f := by
    intro a b e
    have w := hf a
    rw [e] at w
    have h := monochrome A hx hi _ _ _ w (hf b)
    exact (recover a).symm.trans (by rw [e,h,recover])
  obtain ⟨j,e⟩ := Finite.surjective_of_injective inj p
  have z' := (near A hx hi _ _ (hf j)).2
  rw [e,hp,sub_self,inner_zero_right] at z'
  linarith [(loss_bounds n m).2]

end MaxSim.Tracks
