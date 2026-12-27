import MaxSim.Six

/-! Explicit integer coordinates and common denominators, with polynomial height. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Frame

variable {I J : Type} [Fintype I] (F : Frame I J)

def mag (m : ℕ) : ℕ := 16384 * m^9

def auxSq (m t : ℕ) : ℕ := (t*m^3)^2 + (t^2*m^2)^2 + (t^3*m)^2 + (t^4)^2

def qDen (m t : ℕ) : ℕ := 5 * (mag m ^ 2 + auxSq m t)

def qNum (m t : ℕ) (s : Bool) : Fin 6 → ℤ :=
  let k : ℤ := mag m
  let z : ℤ := k^2 - (auxSq m t : ℤ)
  let n : ℤ := m
  let a : ℤ := t
  ![4*z,(if s then 3 else -3)*z,10*k*a*n^3,10*k*a^2*n^2,10*k*a^3*n,10*k*a^4]

def cDen (m : ℕ) : ℕ := 128 * mag m

def cNum (m x y w : ℕ) : Fin 6 → ℤ :=
  let u : ℤ := x
  let v : ℤ := y
  let p : ℤ := w
  let s : ℤ := 32768 * (m:ℤ)^5
  ![-5*u*v*p^2,0,s*m*((u+v)*p^2+2*p*u*v),
    -(s*m^2)*(u*v+2*p*(u+v)+p^2),s*m^3*(u+v+2*p),-(s*m^4)]

def sizeBound (m : ℕ) : ℕ := 2147483648 * m^18

/-- Pointwise decoding with a genuinely positive denominator. -/
def decoded (v : V) (d : ℕ) (num : Fin 6 → ℤ) : Prop :=
  ∀ i, (d:ℝ)*v i = (num i:ℝ)

theorem qDen_bounds {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    0 < qDen m t ∧ qDen m t ≤ sizeBound m := by
  have h : auxSq m t ≤ 4*m^8 := by
    unfold auxSq
    calc
      _ ≤ (m*m^3)^2 + (m^2*m^2)^2 + (m^3*m)^2 + (m^4)^2 := by gcongr
      _ = _ := by ring
  have e := Nat.pow_le_pow_right hm (show 8 ≤ 18 by decide)
  unfold qDen mag sizeBound
  constructor
  · positivity
  · nlinarith

theorem cDen_bounds {m : ℕ} (hm : 0 < m) : 0 < cDen m ∧ cDen m ≤ sizeBound m := by
  have e := Nat.pow_le_pow_right hm (show 9 ≤ 18 by decide)
  unfold cDen mag sizeBound
  exact ⟨by positivity,by nlinarith⟩

theorem decoded_size {v : V} {d z : ℕ} {num : Fin 6 → ℤ} (h : decoded v d num)
    (bounded : ‖v‖ ≤ 1) (hd : d ≤ z) (i : Fin 6) : |num i| ≤ (z : ℤ) := by
  have b : ‖v i‖ ≤ 1 := (PiLp.norm_apply_le v i).trans bounded
  have : |(num i:ℝ)| ≤ (z:ℝ) := by
    rw [← h i,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
    rw [Real.norm_eq_abs] at b
    exact (mul_le_of_le_one_right (Nat.cast_nonneg d) b).trans (by exact_mod_cast hd)
  exact_mod_cast this

variable [Nonempty I]

omit [Nonempty I] in
theorem scaled_node (i : I) : F.node i = (↑(F.code i + 1) : ℝ) / Fintype.card I := by
  simp [node,step,div_eq_mul_inv]

theorem mag_pos : 0 < mag (Fintype.card I) := by unfold mag; positivity

theorem bend_scale (i : I) :
    (mag (Fintype.card I) : ℝ)^2 * bend (eps I) (F.node i) =
      auxSq (Fintype.card I) (F.code i + 1) := by
  rw [scaled_node]
  unfold mag bend poly eps step auxSq
  push_cast
  have pos : 0 < (Fintype.card I : ℝ) := by positivity
  field_simp

theorem gamma_scale (i : I) :
    (qDen (Fintype.card I) (F.code i+1) : ℝ)*gamma (bend (eps I) (F.node i)) =
      5*((mag (Fintype.card I):ℝ)^2 - auxSq (Fintype.card I) (F.code i+1)) := by
  unfold gamma qDen
  push_cast
  rw [← bend_scale]
  have pos : 0 < 1 + bend (eps I) (F.node i) := by linarith [bend_nonneg (eps I) (F.node i)]
  field_simp

theorem tail_scale (i : I) :
    (qDen (Fintype.card I) (F.code i+1) : ℝ)*(2*eps I/(1+bend (eps I) (F.node i))) =
    10*(mag (Fintype.card I):ℝ)*(Fintype.card I:ℝ)^4 := by
  unfold qDen
  push_cast
  rw [← bend_scale]
  have pos : 0 < 1 + bend (eps I) (F.node i) := by linarith [bend_nonneg (eps I) (F.node i)]
  calc
    _ = 10 * (mag (Fintype.card I):ℝ)^2 * eps I := by field_simp; ring
    _ = _ := by
      unfold mag eps step
      have hm : 0 < (Fintype.card I:ℝ) := by positivity
      push_cast
      field_simp


theorem q_decode (i : I) : decoded (F.model.q i)
    (qDen (Fintype.card I) (F.code i + 1))
    (qNum (Fintype.card I) (F.code i + 1) (F.sign i)) := by
  intro k
  have a := F.gamma_scale i
  have b := F.tail_scale i
  have hm : 0 < (Fintype.card I : ℝ) := by positivity
  fin_cases k <;> simp [model,query,vec,qNum]
  · linarith only [a]
  · cases h : F.sign i <;> simp [sg] <;> linarith only [a]
  all_goals
    rw [← mul_assoc,b,scaled_node]
    push_cast
    field_simp

theorem c_decode (j : J) : decoded (F.model.c j) (cDen (Fintype.card I))
    (cNum (Fintype.card I) (F.code (F.a j)+1) (F.code (F.b j)+1) (F.code (F.c j)+1)) := by
  intro k
  have hm : 0 < (Fintype.card I : ℝ) := by positivity
  fin_cases k <;>
    simp [model,centre,vec,cNum,cDen,mag,scaled_node,b0,b1,b2,b3,eps,step] <;>
    field_simp <;> ring

theorem gap_exact : gap I = 1 / (128 * (mag (Fintype.card I) : ℝ)) := by
  unfold gap eps step mag
  have hm : 0 < (Fintype.card I:ℝ) := by positivity
  push_cast
  field_simp

theorem barrier_exact :
    barrier I = ((64 * Fintype.card I * mag (Fintype.card I) : ℝ) - 1) /
      (256 * mag (Fintype.card I)) := by
  unfold barrier
  rw [gap_exact]
  have hm : 0 < (mag (Fintype.card I) : ℝ) := by exact_mod_cast mag_pos (I := I)
  field_simp
  ring

/-- Explicit bounded-height representation of a rational vector. -/
def height (v : V) (z : ℕ) : Prop :=
  ∃ (d : ℕ) (num : Fin 6 → ℤ), 0 < d ∧ d ≤ z ∧ (∀ i, |num i| ≤ (z:ℤ)) ∧ decoded v d num

theorem query_bits (i : I) : height (F.model.q i) (sizeBound (Fintype.card I)) := by
  have l := F.valid i
  have d := qDen_bounds (t := F.code i + 1) (Fintype.card_pos (α := I)) l
  exact ⟨_,_,d.1,d.2,decoded_size (F.q_decode i) (F.unit i).le d.2,F.q_decode i⟩

theorem centre_bits (j : J) : height (F.model.c j) (sizeBound (Fintype.card I)) := by
  have d := cDen_bounds (Fintype.card_pos (α := I))
  exact ⟨_,_,d.1,d.2,decoded_size (F.c_decode j)
    ((F.small_centre j).trans (by norm_num)) d.2,F.c_decode j⟩

/-- A single known vector implements a threshold very slightly below the stated
threshold, without summing denominators of the queries. -/
def opp (I : Type) [Fintype I] : V :=
  vec ((5/4)*(barrier I / Fintype.card I)) 0 0 0 0 0

def target : ℝ := ∑ i, ⟪F.model.q i,opp I⟫

theorem opp_decode :
    decoded (opp I) (1024*Fintype.card I*mag (Fintype.card I))
      ![5*(64*(Fintype.card I:ℤ)*(mag (Fintype.card I):ℤ)-1),0,0,0,0,0] := by
  have hm : 0 < (Fintype.card I:ℝ) := by positivity
  have hk : 0 < (mag (Fintype.card I):ℝ) := by exact_mod_cast mag_pos (I := I)
  intro i
  fin_cases i <;> simp [opp,barrier_exact,vec]
  field_simp
  ring

theorem barrier_bounds : 0 < barrier I ∧ barrier I ≤ (Fintype.card I:ℝ)/4 := by
  have h : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold barrier
  constructor <;> linarith [(gap_bounds (I := I)).1,(gap_bounds (I := I)).2]

theorem opp_norm : ‖opp I‖ ≤ 1 := by
  have hm : 0 < (Fintype.card I:ℝ) := by positivity
  have h := (barrier_bounds (I := I)).1
  have z : (5/4)*(barrier I / Fintype.card I) ≤ 1 := by
    have le : barrier I / Fintype.card I ≤ 1/4 :=
      (div_le_iff₀ hm).mpr (by linarith [(barrier_bounds (I := I)).2])
    linarith
  have aux : ⟪opp I,opp I⟫ ≤ 1 := by
    unfold opp
    rw [dot]
    have t : 0 ≤ (5/4)*(barrier I / Fintype.card I) := by positivity
    nlinarith
  rw [real_inner_self_eq_norm_sq] at aux
  nlinarith

theorem opp_bits : height (opp I) (sizeBound (Fintype.card I)) := by
  have pos := mag_pos (I := I)
  have d : 1024*Fintype.card I*mag (Fintype.card I) ≤ sizeBound (Fintype.card I) := by
    have e := Nat.pow_le_pow_right (Fintype.card_pos (α := I)) (show 10 ≤ 18 by decide)
    unfold mag sizeBound
    calc
      _ = 16777216*(Fintype.card I)^10 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide) e
  exact ⟨_,_,by positivity,d,decoded_size opp_decode opp_norm d,opp_decode⟩

omit [Nonempty I] in
theorem opp_score (i : I) :
    ⟪F.model.q i,opp I⟫ = gamma (bend (eps I) (F.node i)) * (barrier I / Fintype.card I) := by
  change ⟪query _ _ _,opp I⟫ = _
  simp only [query,opp,dot]
  ring

theorem target_bounds :
    barrier I - gap I / 64 ≤ F.target ∧ F.target ≤ barrier I := by
  have hm : 0 < (Fintype.card I : ℝ) := by positivity
  have hb := (barrier_bounds (I := I)).1
  let k := barrier I / (Fintype.card I : ℝ)
  have kpos : 0 < k := div_pos hb hm
  have kle : k ≤ 1/4 :=
    (div_le_iff₀ hm).mpr (by linarith [(barrier_bounds (I := I)).2])
  have sk : ∑ _i : I, k = barrier I := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hm.ne'
  constructor
  · have h : ∑ _i : I, (k - 2 * eps I ^ 2) ≤ F.target := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [opp_score]
      change _ ≤ _ * k
      nlinarith only [mul_le_mul_of_nonneg_right (F.gamma_bounds i).1 kpos.le,
        mul_le_mul_of_nonneg_left kle (sq_nonneg (eps I))]
    rw [sum_sub_distrib,sk,sum_const,card_univ,nsmul_eq_mul] at h
    linarith [gap_scale (I := I)]
  · rw [← sk]
    exact sum_le_sum fun i _ ↦ by
      rw [opp_score]
      exact mul_le_of_le_one_left kpos.le (F.gamma_bounds i).2.le

end MaxSim.Frame
