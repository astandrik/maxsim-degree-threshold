import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Exact real MaxSim. Directions and document positions have independent finite index types.
The ball model constrains positions, not individual products. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Input data, without any regularity assumptions. -/
structure Model (I J E : Type) where
  q : I → E
  c : J → E
  r : J → ℝ

namespace Model

variable (M : Model I J E)

/-- Each document token can move within its own Euclidean ball. -/
def feasible (X : J → E) : Prop := ∀ j, ‖X j - M.c j‖ ≤ M.r j

def upper (i : I) (j : J) : ℝ := ⟪M.q i, M.c j⟫ + M.r j * ‖M.q i‖

variable [Fintype J] [Nonempty J]

def row (X : J → E) (i : I) : ℝ := univ.sup' univ_nonempty fun j ↦ ⟪M.q i, X j⟫

def rowHi (i : I) : ℝ := univ.sup' univ_nonempty (M.upper i)

theorem le_row (X : J → E) (i : I) (j : J) : ⟪M.q i, X j⟫ ≤ M.row X i :=
  le_sup' (fun t ↦ ⟪M.q i, X t⟫) (mem_univ j)

theorem le_high (i : I) (j : J) : M.upper i j ≤ M.rowHi i :=
  le_sup' (M.upper i) (mem_univ j)

theorem row_winner (X : J → E) (i : I) : ∃ j, M.row X i = ⟪M.q i, X j⟫ := by
  obtain ⟨j, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := J)) (fun j ↦ ⟪M.q i, X j⟫)
  exact ⟨j, h⟩

theorem inner_cap {x c q : E} {r : ℝ} (h : ‖x - c‖ ≤ r) :
    ⟪q, x⟫ ≤ ⟪q, c⟫ + r * ‖q‖ := by
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm q (x - c))
  rw [inner_sub_right] at h₁
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg q)]

omit [Fintype J] [Nonempty J] in
theorem le_upper {X : J → E} (h : M.feasible X) (i : I) (j : J) :
    ⟪M.q i, X j⟫ ≤ M.upper i j := inner_cap (h j)

theorem row_le_hi {X : J → E} (h : M.feasible X) (i : I) : M.row X i ≤ M.rowHi i := by
  obtain ⟨j, hj⟩ := M.row_winner X i
  exact hj ▸ (M.le_upper h i j).trans (M.le_high i j)

variable [Fintype I]

def score (X : J → E) : ℝ := ∑ i, M.row X i

def totalHi : ℝ := ∑ i, M.rowHi i

/-- Conservative candidate graph. Equality is kept even if the document loses ties. -/
def edge (T : ℝ) (i : I) (j : J) : Prop :=
  T ≤ M.totalHi - M.rowHi i + M.upper i j

theorem winner_edge {X : J → E} {T : ℝ} (h : M.feasible X) (win : T ≤ M.score X)
    {i : I} {j : J} (w : M.row X i = ⟪M.q i, X j⟫) : M.edge T i j := by
  have gap := single_le_sum (f := fun a ↦ M.rowHi a - M.row X a)
    (fun a _ ↦ sub_nonneg.mpr (M.row_le_hi h a)) (mem_univ i)
  rw [sum_sub_distrib, w] at gap
  unfold edge totalHi
  unfold score at win
  linarith [M.le_upper h i j]

end Model

/-- Boundary point maximizing a nonzero direction. -/
def tip (c : E) (r : ℝ) (q : E) : E := c + (r / ‖q‖) • q

theorem tip_in (c : E) {r : ℝ} (hr : 0 ≤ r) (q : E) : ‖tip c r q - c‖ ≤ r := by
  simp only [tip, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr (norm_nonneg q))]
  by_cases h : q = 0
  · simpa [h]
  · exact le_of_eq (div_mul_cancel₀ r (norm_ne_zero_iff.mpr h))

theorem tip_eq (c : E) (r : ℝ) (q : E) : ⟪q, tip c r q⟫ = ⟪q, c⟫ + r * ‖q‖ := by
  rw [tip, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : q = 0
  · simp [h]
  · rw [sq, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

end MaxSim
