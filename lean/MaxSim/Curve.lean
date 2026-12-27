import MaxSim.Setup

/-! A rational fourth-degree exposure on an equally spaced grid. -/
open Finset
noncomputable section
namespace MaxSim
variable {I J : Type}

/-- The first two roots coincide or are adjacent. The last is doubled.
This is merely the shape of the proposed embedding, instantiated below from raw CNF. -/
structure Frame (I J : Type) [Fintype I] where
  code : I → ℕ
  valid : ∀ i, code i < Fintype.card I
  inj : Function.Injective code
  sign : I → Bool
  a : J → I
  b : J → I
  c : J → I
  adjacent : ∀ j, a j = b j ∨ code (a j) + 1 = code (b j) ∨ code (b j) + 1 = code (a j)

namespace Frame

variable [Fintype I] (F : Frame I J)

def link (i : I) (j : J) : Prop := i = F.a j ∨ i = F.b j ∨ i = F.c j

def step (I : Type) [Fintype I] : ℝ := (Fintype.card I : ℝ)⁻¹

def node (i : I) := (F.code i + 1 : ℝ) * step I

def eps (I : Type) [Fintype I] : ℝ := step I ^ 5 / 16384

def gap (I : Type) [Fintype I] : ℝ := eps I * step I ^ 4 / 128

def barrier (I : Type) [Fintype I] : ℝ := (Fintype.card I : ℝ) / 4 - gap I / 2

variable [Nonempty I]

theorem step_bounds : 0 < step I ∧ step I ≤ 1 := by
  have ge : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  exact ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ ge⟩

theorem node_bounds (i : I) : 0 < F.node i ∧ F.node i ≤ 1 := by
  have hv : (F.code i : ℝ) + 1 ≤ Fintype.card I := by exact_mod_cast F.valid i
  rw [node,step,← div_eq_mul_inv]
  have h : 0 < (Fintype.card I : ℝ) := by positivity
  exact ⟨by positivity, (div_le_iff₀ h).mpr (by linarith)⟩

theorem order {i k : I} (h : F.code i < F.code k) :
    F.node i + step I ≤ F.node k := by
  have le : (F.code i : ℝ) + 1 ≤ F.code k := by exact_mod_cast h
  unfold node
  nlinarith [(step_bounds (I := I)).1]

theorem apart {i k : I} (h : i ≠ k) : step I ^ 2 ≤ (F.node i - F.node k) ^ 2 := by
  have hs := (step_bounds (I := I)).1
  rcases lt_or_gt_of_ne (F.inj.ne h) with g|g
  · have e := F.order g
    nlinarith [sq_nonneg (F.node k - F.node i - step I)]
  · have e := F.order g
    nlinarith [sq_nonneg (F.node i - F.node k - step I)]

theorem side {i p q : I} (hp : i ≠ p) (hq : i ≠ q) (ab : F.code p + 1 = F.code q) :
    step I ^ 2 ≤ (F.node i - F.node p) * (F.node i - F.node q) := by
  have hs := (step_bounds (I := I)).1
  have np := F.inj.ne hp
  have nq := F.inj.ne hq
  rcases lt_or_gt_of_ne np with h|h
  · have e := F.order h
    have f := F.order (show F.code i < F.code q by omega)
    calc
      _ = step I * step I := by ring
      _ ≤ (F.node p - F.node i) * (F.node q - F.node i) :=
        mul_le_mul (by linarith) (by linarith) hs.le (by linarith)
      _ = _ := by ring
  · have e := F.order h
    have f := F.order (show F.code q < F.code i by omega)
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hs.le (by linarith)

def quartic (z x y w : ℝ) := (z-x)*(z-y)*(z-w)^2

def eval (i : I) (j : J) := quartic (F.node i) (F.node (F.a j)) (F.node (F.b j))
  (F.node (F.c j))

omit [Nonempty I] in
theorem zero {i : I} {j : J} (h : F.link i j) : F.eval i j = 0 := by
  rcases h with h|h|h <;> simp [eval,quartic,h]

theorem off {i : I} {j : J} (h : ¬F.link i j) : step I ^ 4 ≤ F.eval i j := by
  simp only [link, not_or] at h
  have a : step I ^ 2 ≤ (F.node i-F.node (F.a j))*(F.node i-F.node (F.b j)) := by
    rcases F.adjacent j with e|e|e
    · rw [← e,← sq]
      exact F.apart h.1
    · exact F.side h.1 h.2.1 e
    · rw [mul_comm]
      exact F.side h.2.1 h.1 e
  rw [show step I ^ 4 = step I ^ 2 * step I ^ 2 by ring]
  exact mul_le_mul a (F.apart h.2.2) (sq_nonneg _) ((sq_nonneg _).trans a)

theorem eps_small : 0 < eps I ∧ eps I ≤ 1 / 16384 := by
  obtain ⟨h,k⟩ := step_bounds (I := I)
  unfold eps
  exact ⟨by positivity,div_le_div_of_nonneg_right (pow_le_one₀ h.le k) (by norm_num)⟩

theorem gap_bounds : 0 < gap I ∧ gap I ≤ 1 / 128 := by
  obtain ⟨h,k⟩ := step_bounds (I := I)
  obtain ⟨a,b⟩ := eps_small (I := I)
  have le := pow_le_one₀ h.le k (n:=4)
  unfold gap
  exact ⟨by positivity, by nlinarith⟩

theorem gap_scale :
    (Fintype.card I : ℝ) * eps I ^ 2 = gap I / 128 := by
  have pos : (0:ℝ) < Fintype.card I := by positivity
  simp only [gap,eps,step]
  field_simp
  ring

theorem eps_node : 8 * eps I ^ 2 ≤ step I ^ 4 := by
  obtain ⟨p,h⟩ := step_bounds (I := I)
  have le : step I ^ 10 ≤ step I ^ 4 :=
    pow_le_pow_of_le_one p.le h (by decide)
  unfold eps
  nlinarith [show 0 ≤ step I ^ 4 by positivity]

end Frame
end MaxSim
