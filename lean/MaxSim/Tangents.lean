import MaxSim.Arc

/-! Two-point interpolation in one sign and a double root in the other. -/
open RealInnerProductSpace
noncomputable section
namespace MaxSim.Four

def unitSeg (x : ℝ) := 0 < x ∧ x ≤ 1

def offset (e a b : ℝ) := -(e/8) * a*b / (1+e^2*a*b)
def slope (e a b : ℝ) := (a+b)/(16*(1+e^2*a*b))
def curve (e t : ℝ) := 1/4 + (e/8)*t^2/(1+(e*t)^2)
def delta (e t a b : ℝ) := (e/8)*(t-a)*(t-b)/((1+(e*t)^2)*(1+e^2*a*b))

def make (p d z u : ℝ) : Space := mk (5/8*(p+d)) (5/6*(p-d)) z u

def point (e x y u : ℝ) : Space :=
  make (offset e x y) (offset e u u) (slope e x y) (slope e u u)

theorem projection (p d z u g b : ℝ) (s : Bool) :
    ⟪vector s g b,make p d z u⟫ = g*(if s then p else d) + b*(if s then z else u) := by
  cases s <;> simp only [vector,make,Bool.false_eq_true,↓reduceIte,dot] <;> ring

theorem denominator (e : ℝ) {x y : ℝ} (hx : unitSeg x) (hy : unitSeg y) :
    1 ≤ 1 + e^2*x*y ∧ 1 + e^2*x*y ≤ 1+e^2 := by
  have z := mul_nonneg (mul_nonneg (sq_nonneg e) hx.1.le) hy.1.le
  refine ⟨by linarith,?_⟩
  have u := mul_le_mul hx.2 hy.2 hy.1.le zero_le_one
  nlinarith only [mul_le_mul_of_nonneg_left u (sq_nonneg e)]

theorem coord {e x y : ℝ} (he : 0 < e ∧ e ≤ 1/100) (hx : unitSeg x) (hy : unitSeg y) :
    (-1/100 ≤ offset e x y ∧ offset e x y ≤ 0) ∧
    (0 ≤ slope e x y ∧ slope e x y ≤ 1/8) := by
  have q := (denominator e hx hy).1
  have p : 0 < 1 + e^2*x*y := by linarith
  have u := mul_le_mul hx.2 hy.2 hy.1.le zero_le_one
  have a := mul_nonneg he.1.le (mul_nonneg hx.1.le hy.1.le)
  unfold offset slope
  rw [le_div_iff₀ p,div_le_iff₀ p,le_div_iff₀ (by positivity : 0 < 16*(1+e^2*x*y)),
    div_le_iff₀ (by positivity : 0 < 16*(1+e^2*x*y))]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [mul_le_mul_of_nonneg_left u he.1.le,he.2,
    hx.1,hx.2,hy.1,hy.2]

theorem point_norm {e x y u : ℝ} (he : 0 < e ∧ e ≤ 1/100)
    (hx : unitSeg x) (hy : unitSeg y) (hu : unitSeg u) : ‖point e x y u‖ ≤ 1/4 := by
  obtain ⟨⟨l,r⟩,⟨a,b⟩⟩ := coord he hx hy
  obtain ⟨⟨l',r'⟩,⟨a',b'⟩⟩ := coord he hu hu
  have small (p d : ℝ) (l : -1/100 ≤ p) (r : p ≤ 0) (l' : -1/100 ≤ d) (r' : d ≤ 0) :
      (5/8*(p+d))^2 + (5/6*(p-d))^2 ≤ 1/32 := by
    have h : -1/8 ≤ 5/8*(p+d) ∧ 5/8*(p+d) ≤ 1/8 := by constructor <;> linarith
    have j : -1/8 ≤ 5/6*(p-d) ∧ 5/6*(p-d) ≤ 1/8 := by constructor <;> linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2),
      mul_nonneg (sub_nonneg.mpr j.1) (sub_nonneg.mpr j.2)]
  have w : ⟪point e x y u,point e x y u⟫ ≤ 1/16 := by
    unfold point make
    rw [dot]
    nlinarith only [small _ _ l r l' r',a,b,a',b']
  rw [real_inner_self_eq_norm_sq] at w
  nlinarith

theorem interpolation (e t : ℝ) {a b : ℝ} (ha : unitSeg a) (hb : unitSeg b) :
    curve e t - (cosine (e*t)*offset e a b + sine (e*t)*slope e a b + 1/4) =
      delta e t a b := by
  have z : 0 < 1+e^2*a*b := by linarith [(denominator e ha hb).1]
  unfold curve cosine sine offset slope delta
  field_simp
  ring

theorem deficit (e t : ℝ) {x y u : ℝ} (hx : unitSeg x) (hy : unitSeg y) (hu : unitSeg u)
    (s : Bool) : curve e t - (⟪arc s (e*t),point e x y u⟫+1/4) =
      if s then delta e t x y else delta e t u u := by
  unfold arc point
  rw [projection]
  cases s
  · exact interpolation e t hu hu
  · exact interpolation e t hx hy

end MaxSim.Four
