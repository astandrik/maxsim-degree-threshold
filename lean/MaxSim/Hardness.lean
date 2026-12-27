import MaxSim.Cubic

/-! End-to-end geometric statement for an explicit, fixed, one-token rival.
No graph is supplied as an input to the threshold test. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
namespace Frame
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (F : Frame I J)

/-- Even at the score of the explicit rival, every incident edge has slack. -/
theorem link_strong (all : ∀ i, ∃ j, F.link i j) {i : I} {j : J} (hit : F.link i j) :
    F.target + gap I/8 <
      F.model.totalHi - F.model.rowHi i + F.model.upper i j := by
  have lb (u : I) : 1/4 ≤ F.model.rowHi u := by
    obtain ⟨p,hp⟩ := all u
    apply le_trans _ (F.model.le_high u p)
    rw [F.upper_eq]
    linarith [(F.inside hp).1]
  have total : (Fintype.card I : ℝ)/4 ≤ F.model.totalHi := by
    have h := sum_le_sum (s := univ) fun t _ ↦ lb t
    simpa [Model.totalHi,div_eq_mul_inv] using h
  have budget : eps I ^ 3 / 8 < gap I / 4 := by
    have c1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    apply lt_of_le_of_lt _ (margin (I := I))
    exact le_mul_of_one_le_left (by have := (eps_small (I := I)).1; positivity) c1
  have upper := F.target_bounds.2
  unfold barrier at upper
  rw [F.upper_eq]
  linarith [F.high_cap i,(F.inside hit).1,(gap_bounds (I := I)).1]

theorem off_strong (all : ∀ i, ∃ j, F.link i j) {i : I} {j : J} (miss : ¬F.link i j) :
    F.model.totalHi - F.model.rowHi i + F.model.upper i j < F.target - gap I/8 := by
  obtain ⟨p,hp⟩ := all i
  have h := F.model.le_high i p
  rw [F.upper_eq] at h ⊢
  linarith [F.hi_total,F.outside miss,(F.inside hp).1,F.target_bounds.1,
    (gap_bounds (I := I)).1]

theorem target_edge (all : ∀ i, ∃ j, F.link i j) (i : I) (j : J) :
    F.model.edge F.target i j ↔ F.link i j := by
  have g := (gap_bounds (I := I)).1
  unfold Model.edge
  constructor
  · intro h
    by_contra hn
    linarith [F.off_strong all hn]
  · intro h
    linarith [F.link_strong all h]

/-- Every change to the centre knocks the document below the actual rival. -/
theorem reset_actual (a : F.anchors) {X : J → V} (ok : F.model.feasible X) (j : J)
    (atCentre : X j = F.model.c j) :
    F.model.score X < F.target - gap I/8 := by
  linarith [F.reset a ok j atCentre,F.target_bounds.1,(gap_bounds (I := I)).1]

end Frame

namespace Cubic
open SAT MaxSim.Frame
variable {n m : ℕ} (A : CNF n m)

theorem target_incidence (i : R n m) (j : C n m) :
    (gadget A).model.edge (gadget A).target i j ↔ hit3 A i j :=
  ((gadget A).target_edge (has_link A) i j).trans (link3 _ _ _)

theorem target_degree (j : C n m) :
    #((gadget A).model.neighbours (gadget A).target j) = 3 := by
  have eq : (gadget A).model.neighbours (gadget A).target j =
      (gadget A).model.neighbours (barrier (R n m)) j := by
    ext i
    simp only [Model.mem_neighbours,target_incidence,geometric]
  rw [eq,three]

open scoped Classical in
theorem target_rows (i : R n m) :
    #(univ.filter fun j ↦ (gadget A).model.edge (gadget A).target i j) ≤ 3 := by
  have e : (univ.filter fun j ↦ (gadget A).model.edge (gadget A).target i j) =
      columns A i := by
    ext j
    simp [columns_iff,target_incidence]
  rw [e]
  exact thin_rows A i

theorem target_yes (sat : satisfiable A) :
    ∃ X, (gadget A).model.feasible X ∧
      (gadget A).target + gap (R n m)/8 < (gadget A).model.score X := by
  obtain ⟨X,h,w⟩ := (gadget A).complete ((paint A).mpr sat)
  exact ⟨X,h,by linarith [(gadget A).target_bounds.2,(gap_bounds (I := R n m)).1]⟩

theorem target_no (unsat : ¬satisfiable A) {X : C n m → V}
    (ok : (gadget A).model.feasible X) :
    (gadget A).model.score X < (gadget A).target - gap (R n m)/8 := by
  have h : (gadget A).model.score X < barrier (R n m) - gap (R n m)/4 :=
    lt_of_not_ge fun near ↦ unsat ((paint A).mp ((gadget A).sound ok near))
  linarith [(gadget A).target_bounds.1,(gap_bounds (I := R n m)).1]

/-- Whether a given set of columns determines even the winning ID, with the
uncertain document winning exactly when its score is strictly higher. -/
def determines (read : Set (C n m)) : Prop :=
  ∀ X Y, (gadget A).model.feasible X → (gadget A).model.feasible Y →
    (∀ j ∈ read, X j = Y j) →
    ((gadget A).target < (gadget A).model.score X ↔ (gadget A).target < (gadget A).model.score Y)

theorem all_or_nothing (read : Set (C n m)) :
    determines A read ↔ (satisfiable A → read = Set.univ) := by
  classical
  have hg := (gap_bounds (I := R n m)).1
  constructor
  · intro h sat
    obtain ⟨X,hx,win⟩ := target_yes A sat
    apply Set.eq_univ_of_forall
    intro j
    by_contra miss
    let Y := Function.update X j ((gadget A).model.c j)
    have eq : Y j = (gadget A).model.c j := by simp [Y]
    have he : ∀ p, p ≠ j → Y p = X p := fun p h ↦ Function.update_of_ne h _ _
    have hy : (gadget A).model.feasible Y := by
      intro p
      by_cases e : p = j
      · subst p
        rw [eq,sub_self,norm_zero]
        change (0:ℝ) ≤ 1/4
        norm_num
      · rw [he p e]
        exact hx p
    have same : ∀ p ∈ read, X p = Y p :=
      fun p hp ↦ (he p (by rintro rfl; contradiction)).symm
    have pass := (h X Y hx hy same).mp (by linarith)
    linarith [(gadget A).reset_actual (anchored A) hy j eq]
  · intro h X Y hx hy same
    by_cases sat : satisfiable A
    · have e := funext (fun p ↦ same p (by rw [h sat]; trivial))
      rw [e]
    · exact iff_of_false (by linarith [target_no A sat hx]) (by linarith [target_no A sat hy])

/-- Gap parameter as a rational function of the actual number of rows. -/
def delta (k : ℕ) : ℝ := 1 / (16777216 * (k:ℝ)^9)

theorem delta_eq : delta (Fintype.card (R n m)) = gap (R n m)/8 := by
  rw [gap_exact]
  unfold delta mag
  push_cast
  have h : 0 < (Fintype.card (R n m) : ℝ) := by positivity
  field_simp
  norm_num

open scoped Classical in
/-- Complete statement over any three-literal CNF, with an explicit fixed rival,
a constructed graph, finite rational coordinate bounds and separated thresholds. -/
theorem reduction :
    let F := gadget A
    let M := F.model
    let s := Fintype.card (R n m)
    let z := sizeBound s
    let d := delta s
    let t := ∑ i, ⟪M.q i,opp (R n m)⟫
    s = (n+1)*(8*(m+1)) + m ∧
    Fintype.card (C n m) = 6*(n+1)*(m+1) ∧
    0 < d ∧
    (∀ i, ‖M.q i‖ = 1 ∧ height (M.q i) z) ∧
    (∀ j, M.r j = 1/4 ∧ ‖M.c j‖ ≤ 1/4 ∧ height (M.c j) z) ∧
    (‖opp (R n m)‖ ≤ 1 ∧ height (opp (R n m)) z) ∧
    (∀ j, #(M.neighbours t j) = 3) ∧
    (∀ i, #(univ.filter fun j ↦ M.edge t i j) ≤ 3) ∧
    (∀ i j, M.edge t i j ↔ hit3 A i j) ∧
    (satisfiable A → ∃ X, M.feasible X ∧ t + d < M.score X) ∧
    (¬satisfiable A → ∀ X, M.feasible X → M.score X < t - d) ∧
    (∀ X, M.feasible X → ∀ j, X j = M.c j → M.score X < t - d) ∧
    (∀ read, determines A read ↔ (satisfiable A → read = Set.univ)) := by
  dsimp only
  rw [delta_eq]
  have pos := (gap_bounds (I := R n m)).1
  exact ⟨card_r n m, card_c n m, by positivity,
    fun i ↦ ⟨(gadget A).unit i,(gadget A).query_bits i⟩,
    fun j ↦ ⟨rfl,(gadget A).small_centre j,(gadget A).centre_bits j⟩,
    ⟨opp_norm,opp_bits⟩,target_degree A,target_rows A,target_incidence A,
    target_yes A, fun h _ hx ↦ target_no A h hx,
    fun _ hx j he ↦ (gadget A).reset_actual (anchored A) hx j he,
    all_or_nothing A⟩

end Cubic
end MaxSim
