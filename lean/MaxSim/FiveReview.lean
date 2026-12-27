import MaxSim.FiveLists

/-! Replay the corrections about ties, screening and individual flips.
A single flip is different from switching a whole private pair. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.SAT MaxSim.Cubic
variable {n m : ℕ} (A : CNF n m)

def discreteUpper (i : R n m) (p : C n m) :=
  max ⟪Q i,atSign A p false 1⟫ ⟪Q i,atSign A p true 1⟫
def discreteTop (i : R n m) := univ.sup' univ_nonempty (discreteUpper A i)
def discreteEdge (i : R n m) (p : C n m) :=
  threshold n m ≤ (∑ k, discreteTop A k) - discreteTop A i + discreteUpper A i p

theorem endpoint (i : R n m) (p : C n m) :
    discreteUpper A i p = ⟪Q i,centre A p⟫ + north n m/4 := by
  have le (b : Bool) :
      ⟪Q i,atSign A p b 1⟫ ≤ ⟪Q i,centre A p⟫ + north n m/4 := by
    linarith [upper_dir A i p b (by norm_num : (0:ℝ) ≤ 1)]
  have v : ⟪Q i,atSign A p (shade i) 1⟫ = ⟪Q i,centre A p⟫ + north n m/4 := by
    rw [correct_dir]; ring
  refine le_antisymm (max_le (le false) (le true)) ?_
  rw [← v,discreteUpper]
  cases shade i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem list_top (i : R n m) :
    discreteTop A i = width n m/16 + north n m/4 := by
  apply le_antisymm
  · apply sup'_le
    intro j _
    rw [endpoint]
    by_cases h : hit3 A i j
    · rw [(geom A i j).1 h]
    · linarith [(geom A i j).2 h,(loss_bounds n m).1]
  · obtain ⟨j,h⟩ := has_link A i
    apply le_trans _ (le_sup' (discreteUpper A i) (mem_univ j))
    rw [endpoint,(geom A i j).1 ((link3 A i j).mp h)]

theorem list_screen (i : R n m) (p : C n m) :
    discreteEdge A i p ↔ (instance5 A).edge (threshold n m) i p := by
  rw [screen]
  simp only [discreteEdge,list_top,endpoint,sum_const,card_univ,nsmul_eq_mul]
  have eq := peak n m
  unfold size at eq
  constructor
  · intro h; by_contra bad
    linarith [(geom A i p).2 bad,(loss_bounds n m).1]
  · intro h
    linarith [(geom A i p).1 h,(loss_bounds n m).1]

theorem assignment_perm {b : C n m → Bool} (ok : solves A b) :
    Function.Bijective (fun p ↦ resolve p (b p)) := by
  have sur : Function.Surjective (fun p ↦ resolve p (b p)) := by
    intro a
    obtain ⟨p,v,h⟩ := ok (anchor a)
    exact ⟨p,by dsimp; rw [h]; exact resolves A p a v⟩
  exact ⟨(Finite.injective_iff_surjective).mpr sur,sur⟩

theorem resolve_inj (p : C n m) : Function.Injective (resolve p) := by
  intro s t e
  by_cases h : p.2 = 0
  · simp [resolve,h] at e
    exact e.2
  · cases s <;> cases t <;> simp_all [resolve]

theorem perturb {b d : C n m → Bool} (ok : threshold n m ≤ (instance5 A).score (world A b 1))
    (p : C n m) (same : ∀ j, j ≠ p → b j = d j) (diff : b p ≠ d p) :
    (instance5 A).score (world A d 1) ≤ threshold n m - 17*loss n m/32 := by
  apply illegal
  intro legal
  obtain ⟨u,h⟩ := (assignment_perm A legal).2 (resolve p (b p))
  by_cases c : u = p
  · subst u
    exact diff (resolve_inj p h.symm)
  · apply c
    apply (assignment_perm A ((discrete A b).mp ok)).1
    change resolve u (b u) = resolve p (b p)
    rw [same u c]
    exact h

def tieScale (n m : ℕ) := ((scale n m : ℝ)^2 - 31)/((scale n m:ℝ)^2 - 1)

theorem scale_ok (n m : ℕ) :
    0 < tieScale n m ∧ tieScale n m < 1 := by
  have z : (1024:ℝ) ≤ scale n m := by
    exact_mod_cast Nat.le_mul_of_pos_right 1024 (Nat.pow_pos (n:=3) (rows_pos n m))
  have h : (0:ℝ) < (scale n m:ℝ)^2 - 1 := by nlinarith
  unfold tieScale
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

theorem exact_tie {b : C n m → Bool} (ok : solves A b) :
    (instance5 A).feasible (world A b (tieScale n m)) ∧
    (instance5 A).score (world A b (tieScale n m)) = threshold n m := by
  obtain ⟨a,d⟩ := scale_ok n m
  refine ⟨allowed A b a.le d.le,?_⟩
  rw [world_score A ok a.le]
  have h : (1:ℝ) < scale n m := by exact_mod_cast mag_ge n m
  have p : 0 < (scale n m:ℝ)^2-1 := by nlinarith
  have eq : tieScale n m*north n m = 1 - 16*(1-north n m) := by
    rw [north_int,tieScale]
    field_simp
    ring
  unfold threshold top
  linarith only [loss_scale n m,congrArg (fun t : ℝ ↦ (size n m : ℝ)*t) eq]

end MaxSim.Tracks
