import MaxSim.Spacing

/-! Replacing a sum with unrelated denominators by one small rational rival. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
variable {I : Type} [Fintype I] (t : I → ℝ)

def base (e x : ℝ) := 1/4 + e/8*x^2
def singleLoss (e x : ℝ) := 1 - cosine (e*x)

theorem control {e x : ℝ} (he : 0 < e ∧ e ≤ 1/100)
    (hx : unitSeg x) : 0 ≤ singleLoss e x ∧ singleLoss e x ≤ 2*e^2 ∧
    0 ≤ base e x - curve e x ∧ base e x - curve e x ≤ e^2 ∧
    1/4 ≤ base e x ∧ base e x ≤ 1/2 := by
  have h1 := pow_le_one₀ hx.1.le hx.2 (n := 2)
  have bound : (e*x)^2 ≤ e^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  have hp := posden (e*x)
  have ss : 0 ≤ (e/8)*x^2 ∧ (e/8)*x^2 ≤ 1/4 := by
    constructor
    · have := he.1
      positivity
    · nlinarith [he.1,he.2]
  have diff : base e x - curve e x = (e/8*x^2) * (e*x)^2/(1+(e*x)^2) := by
    unfold base curve; field_simp; ring
  rw [singleLoss,cosine_deficit,diff]
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_,?_,(div_le_iff₀ hp).mpr ?_,?_,?_⟩
  · nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg (e*x))]
  · exact div_nonneg (mul_nonneg ss.1 (sq_nonneg _)) hp.le
  · nlinarith only [bound,mul_le_mul_of_nonneg_right ss.2 (sq_nonneg (e*x)),
      sq_nonneg (e*x),mul_nonneg (sq_nonneg e) (sq_nonneg (e*x))]
  · exact le_add_of_nonneg_right ss.1
  · unfold base; linarith [ss.2]

local notation "M" => Fintype.card I
local notation "e" => eps M
local notation "g" => gap M

def nominal := ∑ i, base e (t i)
def ideal := ∑ i, curve e (t i)
def drift := ∑ i, singleLoss e (t i)
def axis := (nominal t - g/2)/(M:ℝ)
def rival := mk (5/4*axis t) 0 0 0
def threshold := ∑ i, cosine (e*t i) * axis t

theorem rival_score (sgn : I → Bool) :
    ∑ i, ⟪arc (sgn i) (e*t i),rival t⟫ = threshold t := by
  apply sum_congr rfl
  intro i _
  cases h : sgn i <;> simp only [rival,arc,vector,Bool.false_eq_true,↓reduceIte,dot] <;> ring

variable [Nonempty I] (ok : ∀ i, unitSeg (t i))
include ok
theorem drift_bounds : 0 ≤ drift t ∧ drift t ≤ g/16 := by
  have hm : 0 < M := Fintype.card_pos
  unfold drift
  refine ⟨sum_nonneg (fun i _ ↦ (control (eps_range hm) (ok i)).1),?_⟩
  calc
    _ ≤ ∑ _i : I, 2*e^2 := sum_le_sum fun i _ ↦ (control (eps_range hm) (ok i)).2.1
    _ = g/16 := by
      rw [sum_const,card_univ,nsmul_eq_mul,← scales hm]; ring

theorem err_bounds : 0 ≤ nominal t - ideal t ∧ nominal t - ideal t ≤ g/32 := by
  have hm : 0 < M := Fintype.card_pos
  unfold nominal ideal
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i _ ↦ (control (eps_range hm) (ok i)).2.2.1),?_⟩
  calc
    _ ≤ ∑ _i : I, e^2 := sum_le_sum fun i _ ↦ (control (eps_range hm) (ok i)).2.2.2.1
    _ = g/32 := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      linarith only [scales hm]

theorem axis_bounds : 0 < axis t ∧ axis t ≤ 1/2 := by
  have hm : 0 < M := Fintype.card_pos
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have lo : (M:ℝ)*(1/4) ≤ nominal t := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,nominal] using
      sum_le_sum (s:=univ) (fun i _ ↦ (control (eps_range hm) (ok i)).2.2.2.2.1)
  have hi : nominal t ≤ (M:ℝ)*(1/2) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,nominal] using
      sum_le_sum (s:=univ) (fun i _ ↦ (control (eps_range hm) (ok i)).2.2.2.2.2)
  have mp : 0 < (M:ℝ) := by positivity
  unfold axis
  rw [lt_div_iff₀ mp,div_le_iff₀ mp]
  constructor <;> linarith [(g_range hm).1,(g_range hm).2]

theorem rival_norm : ‖rival t‖ ≤ 1 := by
  have a := axis_bounds t ok
  have v : ⟪rival t,rival t⟫ ≤ 1 := by
    rw [rival,dot]
    nlinarith [a.1,a.2]
  rw [real_inner_self_eq_norm_sq] at v
  nlinarith

theorem budget : 7*g/16 ≤ ideal t - threshold t ∧ ideal t - threshold t ≤ 9*g/16 := by
  have hm : 0 < M := Fintype.card_pos
  have d := drift_bounds t ok
  have r := err_bounds t ok
  have h := axis_bounds t ok
  have identity : threshold t = nominal t - g/2 - drift t * axis t := by
    have z : (M:ℝ) * axis t = nominal t - g/2 :=
      mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)
    unfold threshold drift singleLoss
    rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_mul,z]
    ring
  rw [identity]
  have gp := (g_range hm).1
  constructor <;> nlinarith [d.1,d.2,r.1,r.2,h.1,h.2]

end MaxSim.Four
