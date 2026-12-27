import MaxSim.Tracks

/-! An alternative explicit construction. The sign and two planar circles
are encoded in five coordinates. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.Cubic MaxSim.SAT

abbrev W := EuclideanSpace ℝ (Fin 5)
def mk5 (a b c d e : ℝ) : W := WithLp.toLp 2 ![a,b,c,d,e]

theorem dot5 (a b c d e x y z u v : ℝ) :
    ⟪mk5 a b c d e,mk5 x y z u v⟫ = a*x+b*y+c*z+d*u+e*v := by
  simp [mk5,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def swap (k : Bool) (s a b c d : ℝ) : W :=
  if k then mk5 s c d a b else mk5 s a b c d

def polar (s : Bool) := mk5 (Frame.sg s) 0 0 0 0

theorem polar_norm (s : Bool) : ‖polar s‖ = 1 := by
  have v : ⟪polar s,polar s⟫ = 1 := by
    rw [polar,dot5]
    cases s <;> norm_num [Frame.sg]
  rw [real_inner_self_eq_norm_sq] at v
  nlinarith [norm_nonneg (polar s)]

theorem opposite {s t : Bool} (e : s ≠ t) : polar s + polar t = 0 := by
  suffices ⟪polar s + polar t,polar s + polar t⟫ = 0 by
    rw [real_inner_self_eq_norm_sq] at this
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  rw [inner_add_left,inner_add_right,inner_add_right]
  unfold polar
  rw [dot5,dot5,dot5,dot5]
  cases s <;> cases t <;> simp_all [Frame.sg]

def pole (γ β : ℝ) (s k : Bool) (x : ℝ) :=
  swap k (Frame.sg s * γ) (β*X x) (β*Y x) 0 0

theorem pole_norm {γ β : ℝ} (u : γ^2+β^2=1) (s k : Bool) (x : ℝ) :
    ‖pole γ β s k x‖ = 1 := by
  have v : ⟪pole γ β s k x,pole γ β s k x⟫ = 1 := by
    cases k <;> simp only [pole,swap,Bool.false_eq_true,↓reduceIte,dot5]
    all_goals
      linear_combination γ^2 * Frame.sg_sq s + β^2 * unit x + u
  rw [real_inner_self_eq_norm_sq] at v
  nlinarith [norm_nonneg (pole γ β s k x)]

theorem pole_proj (γ β : ℝ) (s k : Bool) (x : ℝ) :
    ⟪pole γ β s k x,polar s⟫ = γ := by
  cases k <;> simp only [polar,pole,swap,Bool.false_eq_true,↓reduceIte,dot5] <;>
    linear_combination γ * Frame.sg_sq s

def centre5 (k : Bool) (a b c : ℝ) : W :=
  swap k 0 (A1 a b/16) (A2 a b/16) (A1 c c/16) (A2 c c/16)

theorem centre5_norm {a b c : ℝ} (k : Bool)
    (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) (hc : 0 < c ∧ c ≤ 1) :
    ‖centre5 k a b c‖ ≤ 1/4 := by
  have v : ⟪centre5 k a b c,centre5 k a b c⟫ ≤ 1/16 := by
    cases k <;> simp only [centre5,swap,Bool.false_eq_true,↓reduceIte,dot5]
    all_goals nlinarith only [chord_norm ha.1 hb.1 ha.2 hb.2,chord_norm hc.1 hc.1 hc.2 hc.2]
  rw [real_inner_self_eq_norm_sq] at v
  nlinarith

theorem same_lane (γ β : ℝ) (s k : Bool) (x a b c : ℝ) :
    ⟪pole γ β s k x,centre5 k a b c⟫ = (β/16) * product x a b := by
  cases k <;> simp only [pole,centre5,swap,Bool.false_eq_true,↓reduceIte,dot5,product] <;> ring

theorem other_lane (γ β : ℝ) (s : Bool) {l k : Bool} (h : l ≠ k) (x a b c : ℝ) :
    ⟪pole γ β s l x,centre5 k a b c⟫ = (β/16) * product x c c := by
  cases l <;> cases k <;> simp_all [pole,centre5,swap,dot5,product] <;> ring

variable {n m : ℕ}
abbrev size (n m : ℕ) := Fintype.card (R n m)
def eta (n m : ℕ) : ℝ := 1/(1024*(size n m:ℝ)^3)
def north (n m : ℕ) : ℝ := (1-eta n m^2)/(1+eta n m^2)
def width (n m : ℕ) : ℝ := 2*eta n m/(1+eta n m^2)
def top (n m : ℕ) : ℝ := 1/4 + width n m/16
def loss (n m : ℕ) : ℝ := width n m/16 * (delta0 n m ^ 2/2)
def threshold (n m : ℕ) := (size n m : ℝ)*top n m-loss n m/2

theorem eta_bounds (n m : ℕ) : 0 < eta n m ∧ eta n m ≤ 1/1024 := by
  have a : (1:ℝ) ≤ size n m := by exact_mod_cast Fintype.card_pos (α:= R n m)
  have b := one_le_pow₀ a (n:=3)
  unfold eta
  exact ⟨by positivity,by gcongr;linarith⟩

theorem width_bounds (n m : ℕ) : eta n m ≤ width n m ∧ width n m ≤ 2*eta n m := by
  obtain ⟨p,h⟩ := eta_bounds n m
  have e : 0 < 1+eta n m ^2 := by positivity
  unfold width
  rw [le_div_iff₀ e,div_le_iff₀ e]
  constructor <;> nlinarith [pow_le_one₀ p.le (show eta n m ≤ 1 by linarith) (n:=2)]

theorem wpos (n m : ℕ) : 0 < width n m :=
  (eta_bounds n m).1.trans_le (width_bounds n m).1

theorem north_exact (n m : ℕ) : 1 - north n m = width n m * eta n m := by
  unfold north width
  have h : 0 < 1 + eta n m ^ 2 := by positivity
  field_simp
  ring

theorem north_bound (n m : ℕ) : 9/10 < north n m := by
  obtain ⟨p,h⟩ := eta_bounds n m
  rw [north,lt_div_iff₀ (by positivity : 0 < 1 + eta n m ^ 2)]
  nlinarith

theorem hemisphere (n m : ℕ) : north n m ^ 2 + width n m ^ 2 = 1 := by
  unfold north width
  have h : 0 < 1 + eta n m ^ 2 := by positivity
  field_simp
  ring

theorem loss_bounds (n m : ℕ) : 0 < loss n m ∧ loss n m < 1/32 := by
  have wp := wpos n m
  have sp := dist_pos n m
  have ds : delta0 n m ≤ 1 := by
    have f : (1:ℝ) ≤ Fintype.card (R n m) :=
      by exact_mod_cast Fintype.card_pos (α:= R n m)
    exact inv_le_one_of_one_le₀ (by linarith)
  unfold loss
  refine ⟨by positivity,?_⟩
  have w : width n m ≤ 2/1024 := by linarith [(eta_bounds n m).2,(width_bounds n m).2]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ sp.le ds (n:=2)) wp.le]

theorem loss_scale (n m : ℕ) :
    (size n m : ℝ)*(1-north n m)/4 = loss n m/32 := by
  rw [north_exact]
  unfold loss delta0 eta
  change (size n m:ℝ)*(_*(1/(1024*(size n m:ℝ)^3)))/4 =
    _/16*((2*(size n m:ℝ))⁻¹^2/2)/32
  have h : 0 < (size n m:ℝ) := by positivity
  field_simp
  ring

theorem numeric_gap (n m : ℕ) :
    1/(524288*(size n m:ℝ)^5) ≤ loss n m/4 := by
  have h : 0 < (size n m:ℝ) := by positivity
  have e : 1/(524288*(size n m:ℝ)^5) = eta n m / 16 * (delta0 n m ^ 2/2)/4 := by
    unfold eta delta0 size
    field_simp
    ring
  rw [e,loss]
  gcongr
  exact (width_bounds n m).1

end MaxSim.Tracks
