import MaxSim.Two

/-! Safe convex marginal penalties beyond degree two, for unit queries. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim

def rad (ρ x : ℝ) : ℝ := x + ρ*x*(x-1)

def penalty (r ρ x : ℝ) := r * (x - Real.sqrt (rad ρ x))

theorem cap_concave {ρ t : ℝ} (r1 : ρ ≤ 1) (ht : 1 ≤ t)
    (lo : 0 ≤ rad ρ (t-1)) (mid : 0 ≤ rad ρ t) (hi : 0 ≤ rad ρ (t+1)) :
    Real.sqrt (rad ρ (t-1)) + Real.sqrt (rad ρ (t+1)) ≤ 2*Real.sqrt (rad ρ t) := by
  let a := Real.sqrt (rad ρ (t-1))
  let b := Real.sqrt (rad ρ t)
  let c := Real.sqrt (rad ρ (t+1))
  have a2 : a^2 = rad ρ (t-1) := Real.sq_sqrt lo
  have b2 : b^2 = rad ρ t := Real.sq_sqrt mid
  have c2 : c^2 = rad ρ (t+1) := Real.sq_sqrt hi
  have pos : 0 ≤ b^2 - ρ := by
    rcases le_total ρ 0 with h|h
    · nlinarith
    · rw [b2,rad]
      nlinarith [mul_nonneg (mul_nonneg h (show 0 ≤ t by linarith)) (sub_nonneg.mpr ht)]
  have e : (b^2-ρ)^2 - (a*c)^2 = (1-ρ)^2 := by
    rw [mul_pow,a2,c2,b2]
    unfold rad
    ring
  have ac : a*c ≤ b^2-ρ := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h pos (by decide : (2:ℕ) ≠ 0)
    nlinarith
  have eq : a^2+c^2 = 2*b^2+2*ρ := by
    rw [a2,b2,c2]
    unfold rad
    ring
  change a+c ≤ 2*b
  have nb : 0 ≤ b := Real.sqrt_nonneg _
  nlinarith only [nb,ac,eq]

theorem marginal {r ρ t : ℝ} (hr : 0 ≤ r) (r1 : ρ ≤ 1) (ht : 1 ≤ t)
    (lo : 0 ≤ rad ρ (t-1)) (mid : 0 ≤ rad ρ t) (hi : 0 ≤ rad ρ (t+1)) :
    penalty r ρ t - penalty r ρ (t-1) ≤ penalty r ρ (t+1) - penalty r ρ t := by
  have g := mul_le_mul_of_nonneg_left (cap_concave r1 ht lo mid hi) hr
  unfold penalty
  linarith

namespace Model
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (M : Model I J E)

/-- Common upper bound on cross-row correlations at one column. -/
def correlation (s : Finset I) (ρ : ℝ) :=
  ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪M.q i,M.q k⟫ ≤ ρ

theorem rad_upper (unit : ∀ i, ‖M.q i‖ = 1) {s : Finset I} {ρ : ℝ}
    (corr : M.correlation s ρ) :
    ‖∑ i ∈ s, M.q i‖^2 ≤ rad ρ (#s) := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have aux (i : I) (hi : i ∈ s) : ⟪M.q i,∑ k ∈ s, M.q k⟫ ≤ 1+ρ*((#s:ℝ)-1) := by
    rw [inner_sum]
    calc
      _ ≤ ∑ k ∈ s, (ρ + if k = i then 1 - ρ else 0) := by
        apply sum_le_sum
        intro k hk
        by_cases e : k = i
        · subst k
          rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,unit]
          linarith
        · rw [ite_eq_right e,add_zero]
          exact corr i hi k hk (Ne.symm e)
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
        simp only [ite_eq_left hi]
        ring
  apply le_trans (sum_le_sum aux)
  rw [sum_const,nsmul_eq_mul,rad]
  exact le_of_eq (by ring)

theorem valid_rad (unit : ∀ i, ‖M.q i‖ = 1) {s : Finset I} {ρ : ℝ}
    (corr : M.correlation s ρ) (k : ℕ) (le : k ≤ #s) : 0 ≤ rad ρ (k:ℝ) := by
  obtain ⟨t,sub,rfl⟩ := exists_subset_card_eq le
  have c : M.correlation t ρ :=
    fun i hi j hj ↦ corr i (sub hi) j (sub hj)
  exact (sq_nonneg _).trans (M.rad_upper unit c)

theorem penalty_lower (unit : ∀ i, ‖M.q i‖ = 1) {s : Finset I} {ρ : ℝ}
    (corr : M.correlation s ρ) (j : J) (hr : 0 ≤ M.r j) :
    penalty (M.r j) ρ (#s) ≤ M.loss j s := by
  have up := M.rad_upper unit corr
  have le := Real.le_sqrt_of_sq_le up
  unfold penalty loss
  simp only [unit, sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left le _) hr

variable [Fintype I] [Fintype J] [Nonempty J] [DecidableEq J]

def relaxed (ρ : J → ℝ) (f : I → J) : ℝ :=
  ∑ j, ((∑ i ∈ fibre f j, (M.rowHi i - M.upper i j)) +
    penalty (M.r j) (ρ j) (#(fibre f j)))

/-- For every true row maximizer in any passing world, a low-cost relaxed routing
using this particular edge exists. Thus rejecting edges above budget is safe. -/
theorem relaxed_screen (unit : ∀ i, ‖M.q i‖ = 1) (hr : ∀ j, 0 ≤ M.r j)
    {T : ℝ} (ρ : J → ℝ) (corr : ∀ j, M.correlation (M.neighbours T j) (ρ j))
    {X : J → E} (ok : M.feasible X) (pass : T ≤ M.score X) {a : I} {p : J}
    (winner : M.row X a = ⟪M.q a,X p⟫) :
    ∃ f, (∀ i, M.edge T i (f i)) ∧ f a = p ∧ M.relaxed ρ f ≤ M.totalHi - T := by
  classical
  choose h he using M.row_winner X
  let f := Function.update h a p
  have all (i : I) : M.row X i = ⟪M.q i,X (f i)⟫ := by
    by_cases e : i = a
    · subst i; simpa [f] using winner
    · simpa [f,e] using he i
  have act (i : I) := M.winner_edge ok pass (all i)
  refine ⟨f,act,by simp [f],?_⟩
  have low : T ≤ M.value f := by
    apply pass.trans
    unfold score
    simp_rw [all]
    exact M.value_ub _ ok
  apply le_trans _ (sub_le_sub_left low M.totalHi)
  rw [M.value_decomposition]
  apply sum_le_sum
  intro j _
  have sub := M.fibre_sub act j
  have c : M.correlation (fibre f j) (ρ j) :=
    fun i hi k hk ↦ corr j i (sub hi) k (sub hk)
  exact add_le_add le_rfl (M.penalty_lower unit c j (hr j))

end Model
end MaxSim
