import MaxSim.Lists

/-! Explicit integer coordinates from ranks. This file needs no real-valued
comparison to produce a packet. A packet need not be reduced to lowest terms. -/
open Finset
namespace MaxSim.Four

structure Packet where
  den : ℕ
  num : Fin 4 → ℤ

def scale (m : ℕ) := 1024*m^3
def width (m : ℕ) := scale m * m
def bound (m : ℕ) := 1125899906842624 * m^16

def emitQ (m x : ℕ) (s : Bool) : Packet :=
  let w := width m
  let d : ℤ := (w:ℤ)^2-(x:ℤ)^2
  let r : ℤ := 10*(w:ℤ)*x
  ⟨5*(w^2+x^2),if s then ![4*d,3*d,r,0] else ![4*d,-3*d,0,r]⟩

def emitC (m a b c : ℕ) : Packet :=
  let x := width m^2+a*b
  let y := width m^2+c*c
  let u : ℤ := (a:ℤ)*b*y
  let v : ℤ := (c:ℤ)*c*x
  let k := (scale m : ℤ)
  ⟨192*x*y,![-15*k*(u+v),-20*k*(u-v),
    12*(m:ℤ)*k^2*((a:ℤ)+b)*y,12*(m:ℤ)*k^2*((c:ℤ)+c)*x]⟩

def emitY (m ss : ℕ) : Packet :=
  ⟨256*scale m*m^3, ![5*(16*(scale m:ℤ)*(m:ℤ)^3+8*(ss:ℤ)-1),0,0,0]⟩

def Represents (m : ℕ) (pkt : Packet) (v : Space) : Prop :=
  0 < pkt.den ∧ pkt.den ≤ bound m ∧ (∀ i, |pkt.num i| ≤ (bound m : ℤ)) ∧
    ∀ i, (pkt.den:ℝ) * v i = (pkt.num i:ℝ)

variable {m a b c : ℕ}

theorem verified {p : Packet} {v : Space} (hd : 0 < p.den) (le : p.den ≤ bound m)
    (hv : ‖v‖ ≤ 1) (eq : ∀ i, (p.den:ℝ)*v i = (p.num i:ℝ)) : Represents m p v := by
  refine ⟨hd,le,?_,eq⟩
  intro i
  have small : ‖v i‖ ≤ 1 := (PiLp.norm_apply_le v i).trans hv
  rw [Real.norm_eq_abs] at small
  have t : |(p.num i:ℝ)| ≤ (bound m:ℝ) := by
    rw [← eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg p.den)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg p.den) small).trans (by exact_mod_cast le)
  exact_mod_cast t

theorem wide (hm : 0 < m) : 0 < width m ∧ m ≤ width m := by
  have p : 1 ≤ m^3 := Nat.pow_pos hm
  unfold width scale
  exact ⟨by positivity, Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem q_bound (hm : 0 < m) (ha : a ≤ m) (s : Bool) :
    (emitQ m a s).den ≤ bound m := by
  have h := ha.trans (wide hm).2
  change 5*(width m^2+a^2) ≤ _
  calc
    _ ≤ 5*(width m^2+width m^2) := by gcongr
    _ = 10485760 * m^8 := by unfold width scale; ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide : 8 ≤ 16))

theorem c_bound (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    (emitC m a b c).den ≤ bound m := by
  have aa := ha.trans (wide hm).2
  have bb := hb.trans (wide hm).2
  have cc := hc.trans (wide hm).2
  change 192*(width m^2+a*b)*(width m^2+c*c) ≤ _
  calc
    _ ≤ 192*(width m^2+width m*width m)*(width m^2+width m*width m) := by gcongr
    _ = 844424930131968 * m^16 := by unfold width scale; ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (le_refl _)

theorem y_bound (hm : 0 < m) (ss : ℕ) : (emitY m ss).den ≤ bound m := by
  change 256*scale m*m^3 ≤ _
  calc
    _ = 262144*m^6 := by unfold scale; ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide : 6 ≤ 16))

theorem scale_inv (m : ℕ) : eps m = (scale m:ℝ)⁻¹ := by
  simp only [eps,step,scale]
  push_cast
  rw [mul_inv,inv_pow]
  ring

theorem grid_div (m x : ℕ) : grid m x = ((x+1:ℕ):ℝ)/(m:ℝ) := by
  rw [grid,step,div_eq_mul_inv]
  push_cast
  rfl

theorem trig (hm : 0 < m) (j : ℕ) :
    cosine (eps m * grid m j) =
      ((width m:ℝ)^2-((j+1:ℕ):ℝ)^2)/((width m:ℝ)^2+((j+1:ℕ):ℝ)^2) ∧
    sine (eps m * grid m j) =
      2*(width m:ℝ)*((j+1:ℕ):ℝ)/((width m:ℝ)^2+((j+1:ℕ):ℝ)^2) := by
  have b : 0 < (width m:ℝ) := by exact_mod_cast (wide hm).1
  have z : eps m * grid m j = ((j+1:ℕ):ℝ)/(width m:ℝ) := by
    rw [scale_inv,grid_div,width,Nat.cast_mul]
    field_simp
  rw [z]
  unfold cosine sine
  constructor <;> field_simp

theorem query_packet (hm : 0 < m) (a : ℕ) (ha : a < m) (s : Bool) :
    Represents m (emitQ m (a+1) s) (arc s (eps m * grid m a)) := by
  have w := (wide hm).1
  have hw : 0 < (width m:ℝ) := by positivity
  refine verified ?_ (q_bound hm (Nat.succ_le_of_lt ha) s) (arc_length _ _).le ?_
  · simp only [emitQ]; positivity
  obtain ⟨co,si⟩ := trig hm a
  intro i
  unfold arc
  rw [co,si]
  cases s <;> fin_cases i <;> simp [vector,emitQ,mk] <;> field_simp <;> ring

theorem offsets (hm : 0 < m) (a b : ℕ) :
    let B := (scale m:ℝ)
    let L := (width m:ℝ)
    let x := ((a+1:ℕ):ℝ)
    let y := ((b+1:ℕ):ℝ)
    offset (eps m) (grid m a) (grid m b) = -B*x*y/(8*(L^2+x*y)) ∧
      slope (eps m) (grid m a) (grid m b) = m*B^2*(x+y)/(16*(L^2+x*y)) := by
  have k : 0 < (scale m : ℝ) := by unfold scale; positivity
  dsimp only
  rw [scale_inv,grid_div,grid_div,width,Nat.cast_mul]
  unfold offset slope
  constructor <;> field_simp

theorem point_packet (hm : 0 < m) (ha : a < m) (hb : b < m) (hc : c < m) :
    Represents m (emitC m (a+1) (b+1) (c+1))
      (point (eps m) (grid m a) (grid m b) (grid m c)) := by
  have w := (wide hm).1
  have hw : 0 < (width m:ℝ) := by positivity
  refine verified ?_ (c_bound hm (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt hb)
    (Nat.succ_le_of_lt hc)) ((point_norm (eps_range hm) (node_bounds ha)
      (node_bounds hb) (node_bounds hc)).trans (by norm_num)) ?_
  · simp only [emitC]; positivity
  obtain ⟨off,sl⟩ := offsets hm a b
  obtain ⟨off',sl'⟩ := offsets hm c c
  intro i
  unfold point
  rw [off,sl,off',sl']
  fin_cases i <;> simp [emitC,make,mk] <;> field_simp <;> ring

variable {I : Type} [Fintype I] [Nonempty I] (idx : I → ℕ)
local notation "M" => Fintype.card I

def squares := ∑ i, (idx i + 1)^2

omit [Nonempty I] in
theorem price :
    nominal (fun i ↦ grid M (idx i)) = (M:ℝ)/4 +
      (squares idx:ℝ)/(8*(scale M:ℝ)*(M:ℝ)^2) := by
  have h (i : I) :
      base (eps M) (grid M (idx i)) = 1/4 +
        (((idx i+1:ℕ)^2:ℕ):ℝ) / (8*(scale M:ℝ)*(M:ℝ)^2) := by
    rw [scale_inv,grid_div,base,Nat.cast_pow]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp only [nominal,h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_div,squares,Nat.cast_sum]
  ring

theorem price_int : ((emitY M (squares idx)).den:ℝ) *
      (5/4 * axis (fun i ↦ grid M (idx i))) =
      (5:ℝ)*(16*(scale M:ℝ)*(M:ℝ)^3+8*(squares idx:ℝ)-1) := by
  have hm : 0 < M := Fintype.card_pos
  have k : 0 < (scale M : ℝ) := by unfold scale; positivity
  rw [axis,price,gap,scale_inv,step]
  simp only [emitY,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem rival_packet (ok : ∀ i, idx i < M) :
    Represents M (emitY M (squares idx)) (rival (fun i ↦ grid M (idx i))) := by
  have hm : 0 < M := Fintype.card_pos
  refine verified ?_ (y_bound hm _) (rival_norm _ (fun i ↦ node_bounds (ok i))) ?_
  · simp only [emitY,scale]; positivity
  intro i
  fin_cases i <;> simp [rival,mk,emitY]
  simpa [emitY] using price_int idx

end MaxSim.Four
