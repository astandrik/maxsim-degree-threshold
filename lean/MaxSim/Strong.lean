import MaxSim.Four

/-! A token is a unique row winner by a quantitative margin.
Neither a tie-breaking choice among maximizers nor a coloring is supplied. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m) (w : Wiring A)
local notation "M" => Fintype.card (Row A)
local notation "e" => eps M
local notation "g" => gap M

def strong (X : Col A → Space) (i : Row A) (j : Col A) : Prop :=
  curve e (param A i) - g < ⟪query A i, X j⟫

variable [NeZero m] {X : Col A → Space} (hx : (model A w).feasible X)
include hx

theorem row_cost (i : Row A) :
    curve e (param A i) - (model A w).row X i ≤
      ideal (param A) - (model A w).score X := by
  have d := single_le_sum (s:=univ) (f:=fun k ↦
    (model A w).rowHi k - (model A w).row X k)
    (fun l _ ↦ sub_nonneg.mpr ((model A w).row_le_hi hx l)) (mem_univ i)
  rw [sum_sub_distrib,best] at d
  change _ ≤ (model A w).totalHi - (model A w).score X at d
  rwa [total] at d

theorem strong_hit {i : Row A} {j : Col A} (q : strong A X i j) :
    j ∈ members A w i ∧ 1/4 - g < ⟪query A i,X j - center A w j⟫ := by
  have inc : j ∈ members A w i := by
    by_contra h
    exact q.not_ge (((model A w).le_upper hx i j).trans ((actual A w i j).2 h))
  refine ⟨inc,?_⟩
  have a := (actual A w i j).1 inc
  change ⟪query A i,center A w j⟫ + 1/4*‖query A i‖ = _ at a
  rw [unit] at a
  rw [inner_sub_right]
  unfold strong at q
  linarith

theorem strong_agree {i k : Row A} {j : Col A} (v : strong A X i j) (u : strong A X k j) :
    sign A i = sign A k := by
  by_contra h
  have p := mixed h (close (size_pos A) (inside A i)) (close (size_pos A) (inside A k))
  have z := (le_abs_self _).trans (abs_real_inner_le_norm
    (query A i + query A k) (X j-center A w j))
  have bd : ‖query A i + query A k‖ * ‖X j-center A w j‖ ≤ 8/5*(1/4:ℝ) :=
    mul_le_mul p (hx j) (norm_nonneg _) (by norm_num)
  rw [inner_add_left] at z
  linarith [(strong_hit A w hx v).2,(strong_hit A w hx u).2,(g_range (size_pos A)).2]

theorem extension (hi : ideal (param A)-g < (model A w).score X) :
    ∃ b, legal A w b ∧ ∀ i j, strong A X i j → b j = sign A i := by
  classical
  let b (j : Col A) := decide (∃ i, sign A i = true ∧ strong A X i j)
  have works (i : Row A) (j : Col A) (z : strong A X i j) : b j = sign A i := by
    cases h : sign A i
    · apply decide_eq_false
      rintro ⟨k,u,v⟩
      exact Bool.false_ne_true (h.symm.trans ((strong_agree A w hx z v).trans u))
    · exact decide_eq_true ⟨i,h,z⟩
  refine ⟨b,?_,works⟩
  intro i
  obtain ⟨j,v⟩ := (model A w).row_winner X i
  have z : strong A X i j := by
    unfold strong
    change _ = ⟪query A i,X j⟫ at v
    rw [← v]
    linarith only [hi,row_cost A w hx i]
  exact ⟨j,(strong_hit A w hx z).1,works i j z⟩

theorem unique_strong (hi : ideal (param A)-g < (model A w).score X) (p : Col A) :
    ∃ i, ∀ j, strong A X i j ↔ j = p := by
  classical
  obtain ⟨b,legalb,works⟩ := extension A w hx hi
  have full (i : Row A) : ∃ j, strong A X i j := by
    obtain ⟨j,v⟩ := (model A w).row_winner X i
    refine ⟨j,?_⟩
    change _ = ⟪query A i,X j⟫ at v
    rw [strong,← v]
    linarith only [hi,row_cost A w hx i]
  by_contra miss
  have avoid (i : Row A) : ∃ j, j ≠ p ∧ strong A X i j := by
    by_contra! none
    have only (j) (good : strong A X i j) : j = p := by
      by_contra neq
      exact none j neq good
    obtain ⟨k,hk⟩ := full i
    apply miss
    refine ⟨i,fun j ↦ ⟨only j,?_⟩⟩
    intro jp
    rwa [jp,← only k hk]
  let d := Function.update b p (!b p)
  have same (j : Col A) (ne : j ≠ p) : b j = d j := by simp [d,ne]
  have legal' : legal A w d := by
    intro i
    obtain ⟨j,h,s⟩ := avoid i
    exact ⟨j,(strong_hit A w hx s).1,(same j h).symm.trans (works i j s)⟩
  have bad := isolated p legalb legal' same
  simp [d] at bad

theorem decisive (hi : cutoff A - g/4 ≤ (model A w).score X) (p : Col A) :
    ∃ i, (model A w).row X i = ⟪query A i,X p⟫ ∧
      ∀ j, j ≠ p → ⟪query A i,X j⟫ + 3*g/16 ≤ ⟪query A i,X p⟫ := by
  have defic : ideal (param A) - (model A w).score X ≤ 13*g/16 := by
    unfold cutoff at hi
    linarith only [hi,(budget _ (inside A)).2]
  have gp := (g_range (size_pos A)).1
  obtain ⟨i,only⟩ := unique_strong A w hx (by linarith) p
  obtain ⟨j,h⟩ := (model A w).row_winner X i
  have rc := row_cost A w hx i
  change _ = ⟪query A i,X j⟫ at h
  have jp := (only j).mp (by rw [strong,← h]; linarith)
  subst j
  refine ⟨i,h,fun k ne ↦ ?_⟩
  have bad := mt (only k).mp ne
  unfold strong at bad
  linarith

theorem no_sharp (noSat : ¬SAT.satisfiable A) :
    (model A w).score X ≤ ideal (param A) - g := by
  by_contra! h
  obtain ⟨b,f,_⟩ := extension A w hx h
  exact noSat ((existence A w).mp ⟨b,f⟩)

theorem reset_sharp (p : Col A) (placed : X p = center A w p) :
    (model A w).score X ≤ ideal (param A) - g := by
  by_contra! h
  obtain ⟨i,u⟩ := unique_strong A w hx h p
  have z := (strong_hit A w hx ((u p).mpr rfl)).2
  rw [placed,sub_self,inner_zero_right] at z
  linarith [(g_range (size_pos A)).2]

end MaxSim.Four
