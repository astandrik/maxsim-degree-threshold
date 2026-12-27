import MaxSim.Two

/-! Separate arithmetic control for degree two. All queries here have norm one.
This is a growing-dimensional instance, distinct from the fixed-dimensional hardness family. -/
open Finset RealInnerProductSpace
namespace MaxSim.Radical

/-- Each base-four digit contributes at most three repeated coordinates. -/
def part (a t : ℕ) (j : Fin 3) : ℕ :=
  if j.val < a / 4^t % 4 then 2^t else 0

theorem digit (a t : ℕ) : (∑ j, part a t j ^ 2) = 4^t * (a/4^t%4) := by
  have h := Nat.mod_lt (a/4^t) (by decide : 0 < 4)
  have q : (2^t:ℕ)^2 = 4^t := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  unfold part
  generalize (a/4^t%4) = d at h ⊢
  interval_cases d <;> norm_num [Fin.sum_univ_succ,q] <;> ring

theorem expand (a k : ℕ) :
    (∑ t : Fin k, ∑ j, part a t.val j ^ 2) = a % 4^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ t : Fin k, ∑ j, part a t.val j ^ 2) + (∑ j, part a k j ^ 2) = _
    rw [ih,digit,pow_succ,Nat.mod_mul]

abbrev Aux (k : ℕ) := Fin k × Fin 3
abbrev Space (n k : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Aux k ⊕ Aux k)

noncomputable section
variable {n k : ℕ}

def code (k a : ℕ) (p : Aux k) : ℝ := part a p.1.val p.2

theorem energy {a : ℕ} (ha : a < 4^k) :
    (∑ u, code k a u ^ 2) = (a:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [code]
  exact_mod_cast (expand a k).trans (Nat.mod_eq_of_lt ha)

def P (k : ℕ) (a : Fin n → ℕ) (i : Fin n) : Space n k :=
  WithLp.toLp 2 <| Sum.elim (fun j ↦ if i = j then 1 else 0)
    (Sum.elim (code k (a i - 1)) (fun _ ↦ 0))

def W (k B : ℕ) (a : Fin n → ℕ) (i : Fin n) : Space n k :=
  WithLp.toLp 2 <| Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ 0) (code k (B^2 - a i)))

variable (a : Fin n → ℕ) (B : ℕ)

theorem pp (i : Fin n) (lo : 0 < a i) (hi : a i ≤ B^2) (bits : B^2 < 4^k) :
    ⟪P k a i,P k a i⟫ = (a i:ℝ) := by
  have e := energy (k:=k) (a:=a i - 1) (by omega)
  rw [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [P]
  rw [e,Nat.cast_sub (by omega:1≤a i)]
  ring

theorem ww (i : Fin n) (hi : a i ≤ B^2) (bits : B^2 < 4^k) :
    ⟪W k B a i,W k B a i⟫ = (B:ℝ)^2 - a i := by
  have e := energy (k:=k) (a:=B^2 - a i) (by omega)
  rw [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [W]
  rw [e,Nat.cast_sub hi,Nat.cast_pow]

theorem pw (i : Fin n) : ⟪P k a i,W k B a i⟫ = 0 := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [P,W]

def q (k B : ℕ) (a : Fin n → ℕ) (r : Fin n × Bool) : Space n k :=
  (B:ℝ)⁻¹ • (P k a r.1 + if r.2 then W k B a r.1 else -W k B a r.1)

theorem unit (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2)
    (pos : 0 < B) (bits : B^2 < 4^k) (r : Fin n × Bool) : ‖q k B a r‖ = 1 := by
  have h : ⟪q k B a r,q k B a r⟫ = 1 := by
    obtain ⟨i,b⟩ := r
    have h0 : 0 < (B:ℝ) := by positivity
    have p := pp a B i (lo i) (hi i) bits
    have w := ww a B i (hi i) bits
    have y := pw (k:=k) a B i
    have z : ⟪W k B a i,P k a i⟫ = 0 := (real_inner_comm _ _).trans y
    cases b <;> simp only [q,↓reduceIte,Bool.false_eq_true,real_inner_smul_right,
      real_inner_smul_left,inner_add_left,inner_add_right,inner_neg_left,
      inner_neg_right,p,w,y,z] <;> field_simp <;> ring
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (q k B a r)]

def amp (n : ℕ) := 1/(4*(n:ℝ))

def base (n B : ℕ) := amp n/B

def radius (n B : ℕ) := base n B/(4*n)

def problem (a : Fin n → ℕ) (k B : ℕ) : MaxSim.Model (Fin n × Bool) (Fin n) (Space n k) where
  q := q k B a
  c j := EuclideanSpace.single (.inl j) (amp n)
  r _ := radius n B

theorem base_eq (k : ℕ) (r : Fin n × Bool) (j : Fin n) :
    ⟪q k B a r,(problem a k B).c j⟫ = if r.1 = j then base n B else 0 := by
  change ⟪q k B a r,EuclideanSpace.single _ _⟫ = _
  rw [EuclideanSpace.inner_single_right]
  obtain ⟨i,b⟩ := r
  cases b <;> simp [q,P,W,base,div_eq_mul_inv]

def Y (k : ℕ) (K : ℕ) : Space n k :=
  WithLp.toLp 2 <| Sum.elim (fun _ ↦ amp n + radius n B*K/n) (fun _ ↦ 0)

theorem point_score (k K : ℕ) (r : Fin n × Bool) :
    ⟪q k B a r,Y (n:=n) B k K⟫ = base n B + radius n B * K / n / B := by
  rw [q,real_inner_smul_left,inner_add_left]
  have h : ⟪W k B a r.1,Y (n:=n) B k K⟫ = 0 := by
    rw [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [W,Y]
  have j : ⟪P k a r.1,Y (n:=n) B k K⟫ = amp n + radius n B*K/n := by
    rw [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [P,Y,mul_ite]
  rw [j]
  split <;> simp only [inner_neg_left,h,neg_zero,add_zero,base] <;> ring

def bound (n B : ℕ) (v : ℝ) := 2*n*base n B + (2*radius n B/B)*v

variable [NeZero n]

theorem rival_score (k K : ℕ) :
    (∑ r, ⟪q k B a r,Y (n:=n) B k K⟫) = bound n B K := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  simp only [point_score,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  push_cast
  unfold bound
  field_simp

theorem base_pos (n B : ℕ) [NeZero n] (h : 0 < B) : 0 < base n B := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold base amp
  positivity

theorem rpos (n B : ℕ) [NeZero n] (h : 0 < B) : 0 < radius n B := by
  have := base_pos n B h
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold radius
  positivity

theorem budget (n B : ℕ) [NeZero n] :
    2*(n:ℝ)*radius n B = base n B/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold radius
  field_simp
  ring

omit [NeZero n] in
theorem upper_eq (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) (i : Fin n × Bool) (j : Fin n) :
    (problem a k B).upper i j = (if i.1 = j then base n B else 0) + radius n B := by
  rw [MaxSim.Model.upper]
  change ⟪q k B a i,(problem a k B).c j⟫ + radius n B * ‖q k B a i‖ = _
  rw [base_eq,unit a B lo hi pos bits,mul_one]

theorem hi_eq (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) (i : Fin n × Bool) :
    (problem a k B).rowHi i = base n B + radius n B := by
  apply le_antisymm
  · apply sup'_le
    intro j _
    rw [upper_eq a B lo hi pos bits]
    split <;> linarith [base_pos n B pos]
  · apply le_trans _ ((problem a k B).le_high i i.1)
    rw [upper_eq a B lo hi pos bits,ite_eq_left rfl]

theorem edge_iff (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) {K : ℕ} (rangeOK : K ≤ n*B) (i : Fin n × Bool) (j : Fin n) :
    (problem a k B).edge (bound n B K) i j ↔ i.1 = j := by
  have total : (problem a k B).totalHi = 2*n*(base n B+radius n B) := by
    unfold MaxSim.Model.totalHi
    simp only [hi_eq a B lo hi pos bits,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast;ring
  have p := base_pos n B pos
  have r := rpos n B pos
  have s : 0 < (B:ℝ) := by positivity
  have d : (2*radius n B/B)*K ≤ 2*n*radius n B := by
    have t : (K:ℝ) ≤ (n:ℝ)*B := by exact_mod_cast rangeOK
    rw [div_mul_eq_mul_div,div_le_iff₀ s]
    nlinarith [mul_le_mul_of_nonneg_left t r.le]
  rw [MaxSim.Model.edge,total,hi_eq a B lo hi pos bits,upper_eq a B lo hi pos bits,bound]
  by_cases eq : i.1 = j
  · rw [ite_eq_left eq,iff_true_intro eq]
    simp;linarith
  · rw [ite_eq_right eq,iff_false_intro eq,iff_false]
    have z : 0 ≤ (2*radius n B/B)*K := by positivity
    nlinarith [budget n B]

omit [NeZero n] in
theorem fibre_eq (j : Fin n) :
    MaxSim.Model.fibre (fun r : Fin n × Bool ↦ r.1) j = {(j,false),(j,true)} := by
  ext ⟨i,b⟩
  cases b <;> simp [MaxSim.Model.fibre]

theorem deg_two (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) {K : ℕ} (rangeOK : K ≤ n*B) (j : Fin n) :
    #((problem a k B).neighbours (bound n B K) j) = 2 := by
  have near : (problem a k B).neighbours (bound n B K) j =
      MaxSim.Model.fibre (fun i : Fin n × Bool ↦ i.1) j := by
    ext i
    rw [MaxSim.Model.mem_neighbours,edge_iff a B lo hi pos bits rangeOK]
    simp [MaxSim.Model.fibre]
  rw [near,fibre_eq]
  simp

omit [NeZero n] in
theorem pqnorm (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) (j : Fin n) :
    ‖q k B a (j,false) + q k B a (j,true)‖ =
    (2/B:ℝ)*Real.sqrt (a j) := by
  have eq : q k B a (j,false) + q k B a (j,true) = (2/B:ℝ) • P k a j := by
    simp only [q,Bool.false_eq_true,↓reduceIte,← smul_add]
    rw [add_add_add_comm,neg_add_cancel,add_zero,← two_smul ℝ,smul_smul]
    rw [div_eq_inv_mul]
  have p0 : 0 ≤ (2/B:ℝ) := by positivity
  have hp : ‖P k a j‖ = Real.sqrt (a j) := by
    have e := pp a B j (lo j) (hi j) bits
    rw [real_inner_self_eq_norm_sq] at e
    rw [← e,Real.sqrt_sq (norm_nonneg _)]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg p0,hp]

omit [NeZero n] in
theorem sum_value (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) :
    (problem a k B).value Prod.fst = bound n B (∑ j, Real.sqrt (a j)) := by
  have each (j : Fin n) :
      ⟪∑ r ∈ MaxSim.Model.fibre (fun r : Fin n × Bool ↦ r.1) j, q k B a r,
        (problem a k B).c j⟫ +
        radius n B*‖∑ r ∈ MaxSim.Model.fibre (fun r : Fin n × Bool ↦ r.1) j, q k B a r‖ =
      2*base n B+(2*radius n B/B)*Real.sqrt (a j) := by
    rw [fibre_eq,sum_pair (by simp : (j,false) ≠ (j,true)),
      pqnorm a B lo hi pos bits,inner_add_left,base_eq,base_eq]
    simp only [↓reduceIte]
    ring
  have eq : (problem a k B).value Prod.fst =
      ∑ j, (2*base n B+(2*radius n B/B)*Real.sqrt (a j)) :=
    sum_congr rfl fun j _ ↦ each j
  rw [eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,bound]
  ring

theorem centre_norm (k : ℕ) (j : Fin n) : ‖(problem a k B).c j‖ ≤ 1/4 := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have p : 0 < (n:ℝ) := by linarith
  have ap : 0 < amp n := by unfold amp;positivity
  have u : ‖(problem a k B).c j‖^2 = amp n ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪EuclideanSpace.single _ _,EuclideanSpace.single _ _⟫ = _
    rw [EuclideanSpace.inner_single_right]
    simp [sq]
  have h : ‖(problem a k B).c j‖ = amp n := by
    nlinarith [norm_nonneg ((problem a k B).c j)]
  rw [h]
  unfold amp
  gcongr
  linarith

theorem rival_norm (k : ℕ) (pos : 0 < B) {K : ℕ} (h : K ≤ n*B) :
    ‖Y (n:=n) B k K‖ ≤ 1 := by
  have nn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have p : 0 < (n:ℝ) := by linarith
  have pb : 0 < (B:ℝ) := by positivity
  let d := amp n + radius n B*K/n
  have hr := rpos n B pos
  have a' : 0 < amp n := by unfold amp; positivity
  have dp : 0 < d := by unfold d; positivity
  have norm : ‖Y (n:=n) B k K‖^2 = n*d^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_sum_type]
    simp [Y,d]
  have dn : (n:ℝ)*d ≤ 1/2 := by
    have u : (K:ℝ) ≤ n*(B:ℝ) := by exact_mod_cast h
    have e : (n:ℝ)*amp n = 1/4 := by unfold amp;field_simp
    have f : radius n B*(n*(B:ℝ)) = amp n/4 := by unfold radius base;field_simp
    unfold d
    rw [mul_add,mul_div_cancel₀ _ p.ne',e]
    nlinarith [mul_le_mul_of_nonneg_left u hr.le]
  have le : d ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left le dp.le,mul_le_mul_of_nonneg_right dn dp.le]

/-- Exact binary comparison remains arithmetically nontrivial even when every
row has a unique surviving edge and all query directions have unit norm. -/
theorem compare_roots (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) (K : ℕ) (rangeOK : K ≤ n*B) :
    let M := problem a k B
    let t := ∑ r, ⟪M.q r,Y (n:=n) B k K⟫
    (∀ i, ‖M.q i‖ = 1) ∧
    (∀ j, ‖M.c j‖ ≤ 1/4) ∧
    ‖Y (n:=n) B k K‖ ≤ 1 ∧
    (∀ i j, M.edge t i j ↔ i.1 = j) ∧
    (∀ j, #(M.neighbours t j) = 2) ∧
    ((∃ X, M.feasible X ∧ t ≤ M.score X) ↔ (K:ℝ) ≤ ∑ i, Real.sqrt (a i)) := by
  dsimp only
  have opp : (∑ r, ⟪(problem a k B).q r,Y (n:=n) B k K⟫) = bound n B K :=
    rival_score a B k K
  rw [opp]
  refine ⟨unit a B lo hi pos bits,centre_norm a B k,rival_norm B k pos rangeOK,
    edge_iff a B lo hi pos bits rangeOK,deg_two a B lo hi pos bits rangeOK,?_⟩
  have ok (j) : 0 ≤ (problem a k B).r j := (rpos n B pos).le
  have slope : 0 < 2*radius n B/(B:ℝ) := by have := rpos n B pos;positivity
  let t := bound n B K
  have iff : t ≤ (problem a k B).value Prod.fst ↔ (K:ℝ) ≤ ∑ i, Real.sqrt (a i) := by
    rw [sum_value a B lo hi pos bits]
    unfold t bound
    exact (add_le_add_iff_left _).trans (mul_le_mul_iff_right₀ slope)
  rw [(problem a k B).active_assignment_iff (T:=t) (pass:=(t ≤ ·))
    ok (fun _ _ le z ↦ z.trans le) (fun _ h ↦ h)]
  constructor
  · rintro ⟨f,h,g⟩
    have eq : f = Prod.fst := funext fun i ↦
      ((edge_iff a B lo hi pos bits rangeOK _ _).mp (h i)).symm
    exact iff.mp (eq ▸ g)
  · exact fun h ↦ ⟨Prod.fst, fun i ↦ (edge_iff a B lo hi pos bits rangeOK _ _).mpr rfl,
      iff.mpr h⟩

omit [NeZero n] in
theorem coord_size : Fintype.card (Fin n ⊕ Aux k ⊕ Aux k) = n + 6*k := by
  simp [Fintype.card_sum,Fintype.card_prod,Aux]
  omega

end
end MaxSim.Radical
