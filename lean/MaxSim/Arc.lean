import MaxSim.Setup

/-! Four coordinates. Two independent intercepts and one slope per sign. -/
open RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
abbrev Space := EuclideanSpace ℝ (Fin 4)
def mk (a b c d : ℝ) : Space := WithLp.toLp 2 ![a,b,c,d]

theorem dot (a b c d x y z u : ℝ) :
    ⟪mk a b c d,mk x y z u⟫ = a*x+b*y+c*z+d*u := by
  simp [mk,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def vector (s : Bool) (g b : ℝ) : Space :=
  if s then mk (4/5*g) (3/5*g) b 0 else mk (4/5*g) (-3/5*g) 0 b

def pole (s : Bool) : Space := vector s 1 0

def cosine (z : ℝ) := (1-z^2)/(1+z^2)
def sine (z : ℝ) := 2*z/(1+z^2)
def arc (s : Bool) (z : ℝ) := vector s (cosine z) (sine z)

theorem posden (z : ℝ) : 0 < 1 + z^2 := by positivity

theorem pyth (z : ℝ) : cosine z^2+sine z^2 = 1 := by
  unfold cosine sine
  field_simp
  ring

theorem length (s : Bool) {g b : ℝ} (unit : g^2+b^2=1) : ‖vector s g b‖ = 1 := by
  have z : ⟪vector s g b,vector s g b⟫ = 1 := by
    cases s <;> simp only [vector,Bool.false_eq_true,↓reduceIte,dot] <;> linarith
  rw [real_inner_self_eq_norm_sq] at z
  nlinarith [norm_nonneg (vector s g b)]

theorem pole_length (s : Bool) : ‖pole s‖ = 1 := length s (by norm_num)
theorem arc_length (s : Bool) (z : ℝ) : ‖arc s z‖ = 1 := length s (pyth z)

theorem proj (s : Bool) (z : ℝ) : ⟪arc s z,pole s⟫ = cosine z := by
  cases s <;> simp only [arc,pole,vector,Bool.false_eq_true,↓reduceIte,dot] <;> ring

theorem cosine_deficit (z : ℝ) : 1-cosine z = 2*z^2/(1+z^2) := by
  unfold cosine
  field_simp
  ring

theorem cosine_range {z : ℝ} (small : 0 ≤ z ∧ z ≤ 1/100) :
    99/100 ≤ cosine z ∧ cosine z ≤ 1 := by
  unfold cosine
  rw [le_div_iff₀ (posden z),div_le_iff₀ (posden z)]
  constructor <;> nlinarith [small.1,small.2]

theorem acute (s t : Bool) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1/100)
    (hy : 0 ≤ y ∧ y ≤ 1/100) : 1/4 < ⟪arc s x,arc t y⟫ := by
  have l : 99/100 * (99/100) ≤ cosine x * cosine y :=
    mul_le_mul (cosine_range hx).1 (cosine_range hy).1 (by norm_num)
      (by linarith [(cosine_range hx).1])
  have b : 0 ≤ sine x * sine y :=
    mul_nonneg (div_nonneg (by linarith [hx.1]) (posden x).le)
      (div_nonneg (by linarith [hy.1]) (posden y).le)
  cases s <;> cases t <;> simp only [arc,vector,Bool.false_eq_true,↓reduceIte,dot] <;>
    linarith

theorem mixed {s t : Bool} {x y : ℝ} (ne : s ≠ t) (hx : 0 ≤ x ∧ x ≤ 1/100)
    (hy : 0 ≤ y ∧ y ≤ 1/100) : ‖arc s x + arc t y‖ ≤ 8/5 := by
  have l : cosine x * cosine y ≤ 1 := by
    nlinarith [(cosine_range hx).1,(cosine_range hx).2,(cosine_range hy).1,
      (cosine_range hy).2]
  have d : ⟪arc s x,arc t y⟫ ≤ 7/25 := by
    cases s <;> cases t <;> first | exact (ne rfl).elim |
      (simp only [arc,vector,Bool.false_eq_true,↓reduceIte,dot]; linarith)
  have z := real_inner_self_eq_norm_sq (x := arc s x + arc t y)
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,arc_length,arc_length,real_inner_comm (arc s x)] at z
  nlinarith

end MaxSim.Four
