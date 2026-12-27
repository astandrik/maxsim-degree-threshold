import MaxSim.Correct

/-! Exact rational alternatives use their own upper endpoints. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m) (w : Wiring A)
local notation "M" => Fintype.card (Row A)
local notation "e" => eps M
local notation "g" => gap M

def choice (p : Col A) (s : Bool) :=
  center A w p + (1/4:ℝ) • pole s

def binUpper (i : Row A) (p : Col A) :=
  max ⟪query A i,choice A w p false⟫ ⟪query A i,choice A w p true⟫

variable [NeZero m]
def binBest (i : Row A) := univ.sup' univ_nonempty (binUpper A w i)

def binEdge (i : Row A) (p : Col A) : Prop :=
  cutoff A ≤ (∑ k, binBest A w k) - binBest A w i + binUpper A w i p

omit [NeZero m] in
theorem sign_hit (i : Row A) (p : Col A) :
    ⟪query A i,choice A w p (sign A i)⟫ =
      (model A w).upper i p - singleLoss e (param A i)/4 := by
  change ⟪query A i,center A w p + _⟫ =
    ⟪query A i,center A w p⟫ + 1/4*‖query A i‖ - _
  rw [inner_add_right,real_inner_smul_right,unit]
  unfold query
  rw [proj,singleLoss]
  ring

theorem opposite (i : Row A) (s : Bool) (bad : s ≠ sign A i) :
    ⟪query A i,pole s⟫ ≤ 7/25 := by
  have a := (cosine_range (close (size_pos A) (inside A i))).2
  unfold query arc pole
  cases d : sign A i <;> cases s <;> simp [d] at bad <;>
    (simp only [vector,dot,Bool.false_eq_true,↓reduceIte]; linarith)

theorem adjusted (i : Row A) (p : Col A) :
    binUpper A w i p = (model A w).upper i p - singleLoss e (param A i)/4 := by
  rw [← sign_hit,binUpper]
  have le (s : Bool) : ⟪query A i,choice A w p s⟫ ≤
      ⟪query A i,choice A w p (sign A i)⟫ := by
    by_cases same : s = sign A i
    · rw [same]
    · unfold choice
      rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      have u : ⟪query A i,pole (sign A i)⟫ = cosine (e*param A i) := proj _ _
      linarith [opposite A i s same,(cosine_range (close (size_pos A) (inside A i))).1]
  exact le_antisymm (max_le (le false) (le true)) (by
    cases sign A i
    · exact le_max_left _ _
    · exact le_max_right _ _)

theorem best_adjusted (i : Row A) :
    binBest A w i = (model A w).rowHi i - singleLoss e (param A i)/4 := by
  apply le_antisymm
  · apply sup'_le
    intro p _
    rw [adjusted]
    exact sub_le_sub_right ((model A w).le_high i p) _
  · obtain ⟨p,h⟩ := (rows A w i).1
    apply le_trans _ (le_sup' (binUpper A w i) (mem_univ p))
    rw [adjusted,best,(actual A w i p).1 h]

theorem same_screen (i : Row A) (p : Col A) :
    binEdge A w i p ↔ (model A w).edge (cutoff A) i p := by
  rw [binEdge,Model.edge]
  simp only [best_adjusted,adjusted,sum_sub_distrib,← sum_div]
  change (cutoff A ≤ (model A w).totalHi - drift (param A)/4 - _ + _) ↔ _
  constructor
  · intro h
    linarith [(drift_bounds _ (inside A)).1]
  · intro h
    have z := (screen A w i p).mp h
    rw [total,best,(actual A w i p).1 z,cutoff]
    linarith [(budget _ (inside A)).1,(drift_bounds _ (inside A)).2,(g_range (size_pos A)).1]

theorem binary_necessary (b : Col A → Bool)
    (h : cutoff A-g/4 ≤ (model A w).score (two A w b)) : legal A w b := by
  intro i
  obtain ⟨j,z⟩ := (model A w).row_winner (two A w b) i
  obtain ⟨jhit,a⟩ := near A w (two_ok A w b) h i j z
  refine ⟨j,jhit,?_⟩
  by_contra bad
  rw [two,add_sub_cancel_left,real_inner_smul_right] at a
  linarith [opposite A i (b j) bad,(g_range (size_pos A)).2]

theorem flip_loses (p : Col A) (b d : Col A → Bool)
    (wins : cutoff A ≤ (model A w).score (two A w b))
    (matchOthers : ∀ j, j ≠ p → b j = d j) (changeOne : b p ≠ d p) :
    (model A w).score (two A w d) < cutoff A-g/4 := by
  by_contra! high
  have h := binary_necessary A w b (by linarith [(g_range (size_pos A)).1])
  exact changeOne (isolated p h (binary_necessary A w d high) matchOthers)

end MaxSim.Four
