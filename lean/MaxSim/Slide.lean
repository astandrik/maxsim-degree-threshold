import MaxSim.Strong

/-! The list optimum separates legal colorings from all other choices.
There is an exact tie at the same centers in the continuous model. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m) (w : Wiring A)
local notation "M" => Fintype.card (Row A)
local notation "e" => eps M
local notation "g" => gap M

def interpolate (b : Col A → Bool) (a : ℝ) (j : Col A) :=
  center A w j + (a/4) • pole (b j)

theorem in_ball (b : Col A → Bool) {a : ℝ} (l : 0 ≤ a) (r : a ≤ 1) :
    (model A w).feasible (interpolate A w b a) := by
  intro j
  change ‖center A w j + _ - center A w j‖ ≤ (1/4:ℝ)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),pole_length]
  linarith

variable [NeZero m]

theorem row_projection (i : Row A) (s : Bool) :
    ⟪query A i,pole s⟫ ≤ cosine (e*param A i) := by
  by_cases hit : s = sign A i
  · subst s; exact (proj _ _).le
  · linarith [opposite A i s hit,(cosine_range (close (size_pos A) (inside A i))).1]

theorem limit_list (i : Row A) :
    binBest A w i = curve e (param A i) - (1-cosine (e*param A i))/4 := by
  rw [best_adjusted,best,singleLoss]

theorem total_list : (∑ i, binBest A w i) = ideal (param A) - drift (param A)/4 := by
  simp only [limit_list,sum_sub_distrib,← sum_div,ideal,drift,singleLoss]

omit [NeZero m] in
theorem sum_cosine :
    (∑ i, cosine (e*param A i)) = (M:ℝ) - drift (param A) := by
  rw [drift]
  simp only [singleLoss,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  ring

theorem interpolate_score {b : Col A → Bool} (ok : legal A w b) {a : ℝ} (l : 0 ≤ a) :
    (model A w).score (interpolate A w b a) =
      ideal (param A) - (M:ℝ)/4 + (a/4)*((M:ℝ) - drift (param A)) := by
  have eq (i : Row A) :
      (model A w).row (interpolate A w b a) i =
        curve e (param A i) - 1/4 + a/4*cosine (e*param A i) := by
    have cap (j : Col A) :
        ⟪query A i,center A w j⟫ + 1/4 ≤ curve e (param A i) := by
      have p := ((model A w).le_high i j).trans_eq (best A w i)
      change ⟪query A i,center A w j⟫+1/4*‖query A i‖ ≤ _ at p
      rwa [unit,mul_one] at p
    apply le_antisymm
    · apply sup'_le
      intro j _
      change ⟪query A i,center A w j + (a/4) • pole (b j)⟫ ≤ _
      rw [inner_add_right,real_inner_smul_right]
      linarith only [cap j,mul_le_mul_of_nonneg_left (row_projection A i (b j))
        (show 0 ≤ a/4 by positivity)]
    obtain ⟨j,p,h⟩ := ok i
    apply le_trans _ ((model A w).le_row _ i j)
    have u := (actual A w i j).1 p
    change ⟪query A i,center A w j⟫ + 1/4*‖query A i‖ = _ at u
    rw [unit] at u
    change _ ≤ ⟪query A i, center A w j + (a/4) • pole (b j)⟫
    rw [inner_add_right,real_inner_smul_right,h]
    have z : ⟪query A i,pole (sign A i)⟫ = cosine (e*param A i) := proj _ _
    rw [z]
    linarith
  unfold Model.score
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_cosine]
  unfold ideal
  ring

theorem attained_list {b : Col A → Bool} (ok : legal A w b) :
    (model A w).score (two A w b) = ∑ i, binBest A w i := by
  rw [total_list]
  change (model A w).score (interpolate A w b 1) = _
  rw [interpolate_score A w ok zero_le_one]
  ring

def fraction :=
  ((M:ℝ) - 4*(ideal (param A) - cutoff A))/((M:ℝ)-drift (param A))

theorem fraction_ok : 0 < fraction A ∧ fraction A < 1 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast size_pos A
  have b := budget _ (inside A)
  have d := (drift_bounds _ (inside A)).2
  obtain ⟨gp,gs⟩ := g_range (size_pos A)
  have p : 0 < (M:ℝ)-drift (param A) := by linarith
  rw [fraction,cutoff,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith [b.1,b.2]

theorem tie_world {b : Col A → Bool} (ok : legal A w b) :
    let X := interpolate A w b (fraction A)
    (model A w).feasible X ∧ (model A w).score X = cutoff A := by
  obtain ⟨l,r⟩ := fraction_ok A
  refine ⟨in_ball _ _ _ l.le r.le,?_⟩
  have hm : (1:ℝ) ≤ M := by exact_mod_cast size_pos A
  have p : 0 < (M:ℝ)-drift (param A) := by
    linarith [(g_range (size_pos A)).2,(drift_bounds _ (inside A)).2]
  rw [interpolate_score A w ok l.le,fraction]
  field_simp
  ring

theorem list_margins : 27*g/64 ≤ (∑ i, binBest A w i) - cutoff A ∧
    (∑ i, binBest A w i) - cutoff A ≤ 9*g/16 := by
  rw [total_list,cutoff]
  have d := drift_bounds _ (inside A)
  obtain ⟨l,r⟩ := budget _ (inside A)
  constructor <;> linarith [d.1,d.2]

theorem illegal_loss {b : Col A → Bool} (bad : ¬legal A w b) :
    (model A w).score (two A w b) ≤ (∑ i, binBest A w i) - g := by
  unfold legal at bad
  push Not at bad
  obtain ⟨i,h⟩ := bad
  have each (k : Row A) : (model A w).row (two A w b) k ≤ binBest A w k := by
    apply sup'_le
    intro j _
    apply le_trans _ (le_sup' (binUpper A w k) (mem_univ j))
    change ⟪query A k,choice A w j (b j)⟫ ≤ _
    cases b j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have miss : (model A w).row (two A w b) i ≤ binBest A w i - g := by
    apply sup'_le
    intro j _
    rw [limit_list]
    change ⟪query A i,center A w j + (1/4:ℝ) • pole (b j)⟫ ≤ _
    rw [inner_add_right,real_inner_smul_right]
    have f : (model A w).upper i j = ⟪query A i,center A w j⟫ + 1/4 := by
      change ⟪query A i,center A w j⟫ + 1/4*‖query A i‖ = _
      rw [unit,mul_one]
    obtain ⟨inG,outG⟩ := actual A w i j
    by_cases c : j ∈ members A w i
    · have t := inG c
      linarith only [opposite A i _ (h j c),f,t,
        (cosine_range (close (size_pos A) (inside A i))).1,(g_range (size_pos A)).2]
    · linarith only [outG c,f,row_projection A i (b j)]
  have r := single_le_sum (s:=univ)
    (f:=fun j ↦ binBest A w j - (model A w).row (two A w b) j)
    (fun l _ ↦ sub_nonneg.mpr (each l)) (mem_univ i)
  rw [sum_sub_distrib] at r
  unfold Model.score
  linarith

end MaxSim.Four
