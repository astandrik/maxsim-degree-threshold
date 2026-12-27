import MaxSim.Tangents

/-! Uniform, inverse polynomial margins on the two grids. -/
noncomputable section
namespace MaxSim.Four
def step (M : ℕ) := (M : ℝ)⁻¹
def eps (M : ℕ) := step M ^ 3 / 1024
def gap (M : ℕ) := eps M * step M ^ 2 / 32
def grid (M a : ℕ) := ((a:ℝ)+1)*step M

variable {M a b x : ℕ}

theorem step_range (hm : 0 < M) : unitSeg (step M) := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hm
  exact ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ h⟩

theorem eps_range (hm : 0 < M) : 0 < eps M ∧ eps M ≤ 1/100 := by
  obtain ⟨a,b⟩ := step_range hm
  have h : step M^3 ≤ 1 := pow_le_one₀ a.le b
  unfold eps
  exact ⟨by positivity,by linarith⟩

theorem g_range (hm : 0 < M) : 0 < gap M ∧ gap M ≤ 1/100 := by
  obtain ⟨a,b⟩ := step_range hm
  obtain ⟨c,d⟩ := eps_range hm
  have h : step M^2 ≤ 1 := pow_le_one₀ a.le b
  unfold gap
  exact ⟨by positivity,by linarith only [d,mul_le_mul_of_nonneg_left h c.le]⟩

theorem g_closed (M : ℕ) : gap M/4 = 1/(131072*(M:ℝ)^5) := by
  unfold gap eps step
  rw [one_div,mul_inv,inv_pow]
  ring

theorem scales (hm : 0 < M) : 2*(M:ℝ)*eps M^2 = gap M/16 := by
  have h : (M:ℝ) ≠ 0 := by positivity
  unfold gap eps step
  field_simp
  ring

theorem node_bounds (h : a < M) : unitSeg (grid M a) := by
  have ht : (a:ℝ)+1 ≤ M := by exact_mod_cast h
  have hp : 0 < (M:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) a)]
  unfold grid step
  rw [← div_eq_mul_inv]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem close (hm : 0 < M) {z : ℝ} (hz : unitSeg z) :
    0 ≤ eps M*z ∧ eps M*z ≤ 1/100 :=
  ⟨mul_nonneg (eps_range hm).1.le hz.1.le,
    (mul_le_of_le_one_right (eps_range hm).1.le hz.2).trans (eps_range hm).2⟩

theorem spaced (hm : 0 < M) (lt : a < b) : grid M a + step M ≤ grid M b := by
  have e : (a:ℝ)+1 ≤ b := by exact_mod_cast lt
  unfold grid
  nlinarith [(step_range hm).1]

theorem apart (hm : 0 < M) (adj : b = a ∨ b = a+1) (na : x ≠ a) (nb : x ≠ b) :
    step M ^ 2 ≤ (grid M x-grid M a)*(grid M x-grid M b) := by
  have p := (step_range hm).1
  rcases lt_or_gt_of_ne na with l|l
  · have y := spaced hm l
    have z := spaced hm (show x < b by omega)
    calc
      _ = step M * step M := by ring
      _ ≤ (grid M a-grid M x)*(grid M b-grid M x) :=
        mul_le_mul (by linarith) (by linarith) p.le (by linarith)
      _ = _ := by ring
  · have y := spaced hm l
    have z := spaced hm (show b < x by omega)
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) p.le (by linarith)

theorem hit (M : ℕ) {t a b : ℝ} (h : t = a ∨ t = b) :
    delta (eps M) t a b = 0 := by
  rcases h with h|h <;> simp [delta,h]

theorem separated (hm : 0 < M) (ha : a < M) (hb : b < M) (hx : x < M)
    (adj : b = a ∨ b = a+1) (na : x ≠ a) (nb : x ≠ b) :
    gap M ≤ delta (eps M) (grid M x) (grid M a) (grid M b) := by
  have pc := (eps_range hm).1
  obtain ⟨l,r⟩ := denominator (eps M) (node_bounds ha) (node_bounds hb)
  obtain ⟨u,v⟩ := close hm (node_bounds hx)
  have d : (1+(eps M*grid M x)^2) * (1+eps M^2*grid M a*grid M b) ≤ 4 := by
    apply le_trans _ (show (2:ℝ)*2 ≤ 4 by norm_num)
    exact mul_le_mul (by nlinarith) (by nlinarith [(eps_range hm).2])
      (by linarith) (by norm_num)
  rw [delta, le_div_iff₀ (mul_pos (posden _) (by linarith))]
  apply (mul_le_mul_of_nonneg_left d (g_range hm).1.le).trans
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left (apart hm adj na nb) pc.le]

end MaxSim.Four
