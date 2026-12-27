import MaxSim.Rival

/-! Explicit integer encodings of the two-track realization. -/
open Finset RealInnerProductSpace
namespace MaxSim.Tracks
open MaxSim.Cubic MaxSim.SAT

variable {n m : ℕ}

/-- No division in the data emitted by the encoder. -/
structure Packet5 where
  den : ℕ
  num : Fin 5 → ℤ

def dimRows (n m : ℕ) := (n+1)*(8*(m+1)) + m

def place (n m : ℕ) := 2*dimRows n m

def scale (n m : ℕ) := 1024 * (dimRows n m)^3

def box (n m : ℕ) := 134217728 * (dimRows n m)^9

def slot (k : Bool) (a b c d e : ℤ) : Fin 5 → ℤ :=
  if k then ![a,d,e,b,c] else ![a,b,c,d,e]

def emitQ (i : R n m) : Packet5 :=
  let r := scale n m
  let h := place n m
  let l := loc i + 1
  let e : ℤ := if shade i then 1 else -1
  let a : ℤ := r
  let b : ℤ := h
  let t : ℤ := l
  ⟨(r^2+1)*(h^2+l^2), slot (lane i) (e*(a^2-1)*(b^2+t^2))
    (2*a*(b^2-t^2)) (4*a*b*t) 0 0⟩

def pointPacket (n m : ℕ) (k : Bool) (x y w : ℕ) : Packet5 :=
  let h := place n m
  let d := h^2+x*y
  let f := h^2+w*w
  let s := (h : ℤ)
  let a := (x : ℤ)
  let b := (y : ℤ)
  let c := (w : ℤ)
  ⟨16*d*f, slot k 0 ((s^2-a*b)*f) (s*(a+b)*f) ((s^2-c*c)*d) (s*(c+c)*d)⟩

def emitC (A : CNF n m) (p : C n m) : Packet5 :=
  let (a,b,c) := pair A p
  pointPacket n m (lane a) (loc a+1) (loc b+1) (loc c+1)

def emitR (n m : ℕ) : Packet5 :=
  let r := scale n m
  let a : ℤ := r
  let s : ℤ := dimRows n m
  ⟨128*(dimRows n m)^2*(r^2-1)*surplus n m,
    ![32*s^3*(a^2+1)+16*a*s^3-a,0,0,0,0]⟩

def correct (n m : ℕ) (p : Packet5) (v : W) : Prop :=
  0 < p.den ∧ p.den ≤ box n m ∧ (∀ i, |p.num i| ≤ (box n m:ℤ)) ∧
    ∀ i, (p.den:ℝ) * v i = (p.num i:ℝ)

theorem cert {p : Packet5} {v : W} (hd : 0 < p.den) (le : p.den ≤ box n m) (b : ‖v‖ ≤ 1)
    (eq : ∀ i, (p.den:ℝ) * v i = (p.num i:ℝ)) : correct n m p v := by
  refine ⟨hd,le,?_,eq⟩
  intro i
  have u : ‖v i‖ ≤ 1 := (PiLp.norm_apply_le v i).trans b
  rw [Real.norm_eq_abs] at u
  have t : |(p.num i:ℝ)| ≤ (box n m:ℝ) := by
    rw [← eq i,abs_mul,abs_of_nonneg (Nat.cast_nonneg p.den)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg p.den) u).trans (by exact_mod_cast le)
  exact_mod_cast t

theorem row_count (n m : ℕ) : size n m = dimRows n m := card_r n m

theorem rows_pos (n m : ℕ) : 0 < dimRows n m := by rw [← row_count];exact Fintype.card_pos

theorem mag_ge (n m : ℕ) : 1 < scale n m := by
  have h := Nat.pow_pos (n:=3) (rows_pos n m)
  unfold scale
  omega

theorem place_pos (n m : ℕ) : 0 < place n m := Nat.mul_pos (by decide) (rows_pos n m)

theorem place_bound (i : R n m) : loc i + 1 ≤ place n m := by
  unfold place
  rw [← row_count]
  exact loc_lt i

theorem q_limit (i : R n m) : (emitQ i).den ≤ box n m := by
  have p := rows_pos n m
  have h := place_bound i
  have e := Nat.pow_le_pow_right p (show 8 ≤ 9 by decide)
  have d : (dimRows n m)^6 ≥ 1 := Nat.pow_pos p
  change (scale n m ^ 2 + 1) * (place n m^2 + (loc i + 1)^2) ≤ _
  calc
    _ ≤ (scale n m ^2 + dimRows n m^6) * (place n m^2 + place n m^2) := by gcongr
    _ = 8388616 * dimRows n m^8 := by unfold scale place; ring
    _ ≤ _ := Nat.mul_le_mul (by decide) e

theorem c_limit (k : Bool) {a b c : ℕ}
    (ha : a ≤ place n m) (hb : b ≤ place n m) (hc : c ≤ place n m) :
    (pointPacket n m k a b c).den ≤ box n m := by
  let d := place n m
  have e := Nat.pow_le_pow_right (rows_pos n m) (show 4 ≤ 9 by decide)
  change 16*(d^2+a*b)*(d^2+c*c) ≤ _
  calc
    _ ≤ 16*(d^2+d*d)*(d^2+d*d) := by gcongr
    _ = 1024 * dimRows n m^4 := by unfold d place;ring
    _ ≤ _ := Nat.mul_le_mul (by decide) e

theorem r_limit (n m : ℕ) : (emitR n m).den ≤ box n m := by
  have le : surplus n m ≤ dimRows n m := by
    unfold surplus dimRows
    nlinarith
  change 128 * dimRows n m^2 * (scale n m^2-1) * surplus n m ≤ _
  calc
    _ ≤ 128 * dimRows n m^2 * scale n m^2 * dimRows n m := by
      gcongr
      exact Nat.sub_le _ _
    _ = box n m := by unfold scale box; ring

theorem north_int (n m : ℕ) :
    north n m = ((scale n m:ℝ)^2-1) / ((scale n m:ℝ)^2+1) := by
  have e : eta n m = 1/(scale n m:ℝ) := by
    rw [eta,row_count,scale]
    push_cast
    rfl
  have h : 0 < (scale n m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mag_ge n m)
  unfold north
  rw [e]
  field_simp

theorem width_int (n m : ℕ) :
    width n m = (2*(scale n m:ℝ)) / ((scale n m:ℝ)^2+1) := by
  have e : eta n m = 1/(scale n m:ℝ) := by
    rw [eta,row_count,scale]
    push_cast
    rfl
  have h : 0 < (scale n m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mag_ge n m)
  unfold width
  rw [e]
  field_simp

theorem grid_int (i : R n m) : z i = ((loc i:ℝ)+1)/(place n m:ℝ) := by
  have h := row_count n m
  unfold size at h
  simp [z,delta0,h,place,div_eq_mul_inv]

theorem trig_int (i : R n m) :
    X (z i) = ((place n m:ℝ)^2-((loc i:ℝ)+1)^2) / ((place n m:ℝ)^2+((loc i:ℝ)+1)^2) ∧
    Y (z i) = (2*(place n m:ℝ)*((loc i:ℝ)+1)) / ((place n m:ℝ)^2+((loc i:ℝ)+1)^2) := by
  have h : 0 < (place n m:ℝ) := by exact_mod_cast place_pos n m
  rw [X,Y,grid_int]
  constructor <;> field_simp

theorem config_int (a b : R n m) :
    A1 (z a) (z b) =
      ((place n m:ℝ)^2-((loc a:ℝ)+1)*((loc b:ℝ)+1)) /
      ((place n m:ℝ)^2+((loc a:ℝ)+1)*((loc b:ℝ)+1)) ∧
    A2 (z a) (z b) =
      (place n m:ℝ)*(((loc a:ℝ)+1)+((loc b:ℝ)+1)) /
      ((place n m:ℝ)^2+((loc a:ℝ)+1)*((loc b:ℝ)+1)) := by
  have h : 0 < (place n m:ℝ) := by exact_mod_cast place_pos n m
  rw [A1,A2,grid_int,grid_int]
  constructor <;> field_simp

theorem packet_query (i : R n m) : correct n m (emitQ i) (Q i) := by
  have h := place_pos n m
  refine cert ?_ (q_limit i) (norm_q i).le ?_
  · unfold emitQ
    dsimp;positivity
  have hp : 0 < (place n m:ℝ) := by exact_mod_cast h
  obtain ⟨x,y⟩ := trig_int i
  intro j
  unfold Q pole
  rw [x,y,north_int,width_int]
  have hd : 0 < (scale n m:ℝ)^2+1 := by positivity
  have hf : 0 < (place n m:ℝ)^2+((loc i:ℝ)+1)^2 := by positivity
  cases hl : lane i <;> fin_cases j <;>
    simp [emitQ,swap,slot,hl,mk5,Frame.sg] <;> field_simp
  all_goals cases h₁ : shade i <;> norm_num
  all_goals ring

theorem packet_point (a b c : R n m) (k : Bool) :
    correct n m (pointPacket n m k (loc a+1) (loc b+1) (loc c+1))
      (centre5 k (z a) (z b) (z c)) := by
  have h := place_pos n m
  refine cert ?_ (c_limit k (place_bound a) (place_bound b) (place_bound c))
    ((centre5_norm k (in_grid a) (in_grid b) (in_grid c)).trans (by norm_num)) ?_
  · unfold pointPacket
    dsimp;positivity
  have p : 0 < (place n m:ℝ) := by exact_mod_cast h
  obtain ⟨x,y⟩ := config_int a b
  obtain ⟨u,v⟩ := config_int c c
  intro i
  unfold centre5
  rw [x,y,u,v]
  cases k <;> fin_cases i <;> simp [pointPacket,swap,slot,mk5] <;> field_simp

theorem packet_centre (A : CNF n m) (p : C n m) :
    correct n m (emitC A p) (centre A p) :=
  packet_point (pair A p).1 (pair A p).2.1 (pair A p).2.2 _

theorem rival_integer (n m : ℕ) :
    ((128*(dimRows n m)^2*((scale n m)^2-1)*surplus n m:ℕ):ℝ) * length n m =
    32*(dimRows n m:ℝ)^3*((scale n m:ℝ)^2+1)+
      16*(scale n m:ℝ)*(dimRows n m:ℝ)^3-(scale n m:ℝ) := by
  have h : (1:ℝ) < scale n m := by exact_mod_cast mag_ge _ _
  have e : 1 ≤ (scale n m)^2 := Nat.pow_pos (by have := mag_ge n m; omega)
  have p : 0 < (dimRows n m:ℝ) := by exact_mod_cast rows_pos n m
  have q := sur_pos n m
  have pos : 0 < (scale n m:ℝ)^2-1 := by nlinarith
  have w : delta0 n m = (2*(dimRows n m:ℝ))⁻¹ := by rw [← row_count]; rfl
  unfold length threshold top loss
  rw [north_int,width_int,w,row_count]
  simp only [Nat.cast_mul,Nat.cast_sub e,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem packet_rival (hm : 0 < m) (n : ℕ) :
    correct n m (emitR n m) (opponent n m) := by
  refine cert ?_ (r_limit n m) (norm_rival hm) ?_
  · have y := rows_pos n m
    have r : 0 < surplus n m := by unfold surplus; positivity
    have s : 0 < scale n m ^ 2 - 1 := by
      apply Nat.sub_pos_of_lt
      have h := mag_ge n m
      nlinarith
    unfold emitR
    dsimp;positivity
  intro i
  fin_cases i <;> simp [emitR,opponent,mk5]
  simpa using rival_integer n m

end MaxSim.Tracks

namespace MaxSim.Tracks
open MaxSim.Cubic MaxSim.SAT
variable {n m : ℕ}

open scoped Classical in
/-- Stronger result with five coordinates and a single bounded opponent.
The source has at least one clause, arbitrary signs, repetitions permitted. -/
theorem five_reduction (A : CNF n m) (hm : 0 < m) :
    let P := instance5 A
    let M := Fintype.card (R n m)
    let t := ∑ i, ⟪P.q i,opponent n m⟫
    let Δ := 1 / (524288*(M:ℝ)^5)
    M = (n+1)*(8*(m+1))+m ∧
    Fintype.card (C n m) = 6*(n+1)*(m+1) ∧
    0 < Δ ∧
    (∀ i, ‖P.q i‖ = 1 ∧ correct n m (emitQ i) (P.q i)) ∧
    (∀ j, P.r j = 1/4 ∧ ‖P.c j‖ ≤ 1/4 ∧ correct n m (emitC A j) (P.c j)) ∧
    (‖opponent n m‖ ≤ 1 ∧ correct n m (emitR n m) (opponent n m)) ∧
    (∀ j, #(P.neighbours t j) = 3) ∧
    (∀ i, #(univ.filter fun j ↦ P.edge t i j) ≤ 3) ∧
    (∀ i j, P.edge t i j ↔ hit3 A i j) ∧
    (satisfiable A → ∃ X, P.feasible X ∧ t + Δ < P.score X) ∧
    (¬satisfiable A → ∀ X, P.feasible X → P.score X < t - Δ) ∧
    (∀ X, P.feasible X → ∀ j, X j = P.c j → P.score X < t - Δ) ∧
    (∀ j, P.needed (t < ·) j ↔ satisfiable A) ∧
    (∀ j, (∃ i, P.prefixTest (t < ·) i (P.upper i j)) ↔ satisfiable A) ∧
    (∀ read, knows A read ↔ (satisfiable A → read = Set.univ)) := by
  dsimp only
  have eq : (∑ i, ⟪(instance5 A).q i,opponent n m⟫) = threshold n m := score_rival
  rw [eq]
  have e := numeric_gap n m
  unfold size at e
  refine ⟨card_r _ _,card_c _ _,by positivity,fun i ↦ ⟨norm_q _,packet_query i⟩,
    fun j ↦ ⟨rfl,norm_c A j,packet_centre A j⟩,
    ⟨norm_rival hm,packet_rival hm n⟩,degree A,degree_row A,screen A,?_,?_,?_,
    necessary A,prefix_sat A,all_needed A⟩
  · intro h
    obtain ⟨X,hx,pass⟩ := yes A h
    exact ⟨X,hx,by linarith⟩
  · intro h X hx
    linarith [no A h hx]
  · intro X hx j eq
    linarith [reset A hx j eq]

end MaxSim.Tracks
