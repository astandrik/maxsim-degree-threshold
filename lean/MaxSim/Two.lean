import MaxSim.Setup

/-! Reduction to the two-slot assignment problem, for ball data and real arithmetic. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Model
variable [Fintype I] [Fintype J] [Nonempty J] (M : Model I J E)

/-- Neighbours after, and only after, numerical screening. -/
def neighbours (T : ℝ) (j : J) : Finset I := by
  classical
  exact univ.filter fun i ↦ M.edge T i j

theorem mem_neighbours {T : ℝ} {i : I} {j : J} :
    i ∈ M.neighbours T j ↔ M.edge T i j := by simp [neighbours]

def light (T : ℝ) (d : ℕ) : Prop := ∀ j, #(M.neighbours T j) ≤ d

/-- One joint use of a token incurs a nonnegative geometric loss. -/
def loss (j : J) (s : Finset I) : ℝ :=
  M.r j * ((∑ i ∈ s, ‖M.q i‖) - ‖∑ i ∈ s, M.q i‖)

omit [Fintype I] [Fintype J] [Nonempty J] [InnerProductSpace ℝ E] in
theorem loss_nn {j : J} (hr : 0 ≤ M.r j) (s : Finset I) : 0 ≤ M.loss j s :=
  mul_nonneg hr (sub_nonneg.mpr (norm_sum_le s M.q))

omit [Fintype I] [Fintype J] [Nonempty J] [InnerProductSpace ℝ E] in
theorem loss_small (j : J) {s : Finset I} (h : #s ≤ 1) : M.loss j s = 0 := by
  rcases show #s = 0 ∨ #s = 1 by omega with h|h
  · simp [loss,card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp [loss]

omit [Fintype I] [Fintype J] [Nonempty J] [InnerProductSpace ℝ E] in
theorem loss_pair [DecidableEq I] (j : J) {a b : I} (h : a ≠ b) :
    M.loss j {a,b} = M.r j * (‖M.q a‖ + ‖M.q b‖ - ‖M.q a + M.q b‖) := by
  simp [loss,sum_pair h]

variable [DecidableEq J]

def fibre (f : I → J) (j : J) : Finset I := univ.filter fun i ↦ f i = j

def value (f : I → J) : ℝ :=
  ∑ j, (⟪∑ i ∈ fibre f j, M.q i, M.c j⟫ + M.r j * ‖∑ i ∈ fibre f j, M.q i‖)

omit [Nonempty J] in
theorem group_sum (f : I → J) (X : J → E) :
    (∑ j, ⟪∑ i ∈ fibre f j, M.q i, X j⟫) = ∑ i, ⟪M.q i, X (f i)⟫ := by
  rw [← sum_fiberwise univ f (fun i ↦ ⟪M.q i, X (f i)⟫)]
  apply sum_congr rfl
  intro j _
  rw [sum_inner]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

omit [Nonempty J] in
theorem value_ub (f : I → J) {X : J → E} (ok : M.feasible X) :
    (∑ i, ⟪M.q i, X (f i)⟫) ≤ M.value f := by
  rw [← M.group_sum]
  exact sum_le_sum fun j _ ↦ inner_cap (ok j)

theorem value_lb (hr : ∀ j, 0 ≤ M.r j) (f : I → J) :
    ∃ X, M.feasible X ∧ M.value f ≤ M.score X := by
  let X := fun j ↦ tip (M.c j) (M.r j) (∑ i ∈ fibre f j, M.q i)
  refine ⟨X,fun j ↦ tip_in _ (hr j) _,?_⟩
  calc
    M.value f = ∑ j, ⟪∑ i ∈ fibre f j, M.q i, X j⟫ :=
      sum_congr rfl fun j _ ↦ (tip_eq _ _ _).symm
    _ = _ := M.group_sum _ _
    _ ≤ M.score X := sum_le_sum fun i _ ↦ M.le_row X i (f i)

/-- Comparing with a fixed rival key allows either strict or weak score comparisons. -/
theorem active_assignment_iff {T : ℝ} {pass : ℝ → Prop}
    (hr : ∀ j, 0 ≤ M.r j) (mono : Monotone pass) (bound : ∀ s, pass s → T ≤ s) :
    (∃ X, M.feasible X ∧ pass (M.score X)) ↔
    (∃ f, (∀ i, M.edge T i (f i)) ∧ pass (M.value f)) := by
  constructor
  · rintro ⟨X,h,win⟩
    choose f hf using M.row_winner X
    refine ⟨f,fun i ↦ M.winner_edge h (bound _ win) (hf i), mono ?_ win⟩
    unfold score
    simp_rw [hf]
    exact M.value_ub f h
  · rintro ⟨f,_,win⟩
    obtain ⟨X,h,le⟩ := M.value_lb hr f
    exact ⟨X,h,mono le win⟩

theorem value_decomposition (f : I → J) :
    M.totalHi - M.value f =
      ∑ j, ((∑ i ∈ fibre f j, (M.rowHi i - M.upper i j)) + M.loss j (fibre f j)) := by
  unfold totalHi value
  rw [← sum_fiberwise univ f M.rowHi, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold fibre upper loss
  rw [sum_sub_distrib, sum_add_distrib, sum_inner, ← Finset.mul_sum]
  ring

/-- Sum of local prices of occupied slots. Slot false is free, true pays once. -/
def charge (T : ℝ) (j : J) (s : Finset I) (b : I → Bool) : ℝ :=
  ∑ i ∈ s, if b i then M.loss j (M.neighbours T j) else 0

omit [DecidableEq J] in
theorem price_lower {T : ℝ} {j : J} (hr : 0 ≤ M.r j) (deg : M.light T 2)
    {s : Finset I} (sub : s ⊆ M.neighbours T j) (b : I → Bool)
    (hin : Set.InjOn b (s : Set I)) : M.loss j s ≤ M.charge T j s b := by
  classical
  by_cases h : #s ≤ 1
  · rw [M.loss_small j h]
    exact sum_nonneg fun i _ ↦ by split <;> simp [M.loss_nn hr]
  have hc : #s = 2 := by have := (card_le_card sub).trans (deg j); omega
  have eq : s = M.neighbours T j := eq_of_subset_of_card_le sub (hc.symm ▸ deg j)
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp hc
  have g : b x ≠ b y :=
    fun v ↦ ne (hin (by simp [e]) (by simp [e]) v)
  unfold charge
  rw [← eq,e,sum_pair ne]
  cases hx : b x <;> cases hy : b y <;> simp_all

omit [DecidableEq J] in
theorem slot_choice {T : ℝ} {j : J} (deg : M.light T 2) {s : Finset I}
    (sub : s ⊆ M.neighbours T j) :
    ∃ b : I → Bool, Set.InjOn b (s : Set I) ∧ M.loss j s = M.charge T j s b := by
  classical
  by_cases h : #s ≤ 1
  · refine ⟨fun _ ↦ false,fun _ hx _ hy _ ↦ card_le_one.mp h _ hx _ hy,?_⟩
    simp [charge,M.loss_small j h]
  have hc : #s = 2 := by have := (card_le_card sub).trans (deg j); omega
  have eq : s = M.neighbours T j := eq_of_subset_of_card_le sub (hc.symm ▸ deg j)
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp hc
  refine ⟨fun i ↦ decide (i = x),?_,?_⟩
  · intro a ha c hc' hsame
    simp only [e,mem_coe,mem_insert,mem_singleton] at ha hc'
    rcases ha with rfl|rfl <;> rcases hc' with rfl|rfl <;> simp_all
  · simp [charge,← eq,e,ne.symm,sum_pair ne]

theorem fibre_sub {T : ℝ} {f : I → J} (active : ∀ i, M.edge T i (f i)) (j : J) :
    fibre f j ⊆ M.neighbours T j := by
  intro i hi
  rw [mem_neighbours, ← (mem_filter.mp hi).2]
  exact active i

/-- One row has unit demand. It chooses one of two slots at an adjacent column. -/
def routing (T : ℝ) (f : I → J) (b : I → Bool) : Prop :=
  (∀ i, M.edge T i (f i)) ∧ Function.Injective (fun i ↦ (f i, b i))

def cost (T : ℝ) (f : I → J) (b : I → Bool) : ℝ :=
  ∑ i, (M.rowHi i - M.upper i (f i) +
    if b i then M.loss (f i) (M.neighbours T (f i)) else 0)

theorem cost_fibres (T : ℝ) (f : I → J) (b : I → Bool) :
    M.cost T f b =
      ∑ j, ((∑ i ∈ fibre f j, (M.rowHi i - M.upper i j)) + M.charge T j (fibre f j) b) := by
  unfold cost
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold charge
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

theorem cheapest_slots {T : ℝ} (deg : M.light T 2)
    {f : I → J} (active : ∀ i, M.edge T i (f i)) :
    ∃ b, M.routing T f b ∧ M.cost T f b = M.totalHi - M.value f := by
  choose t ht ct using fun j ↦ M.slot_choice deg (M.fibre_sub active j)
  let b : I → Bool := fun i ↦ t (f i) i
  refine ⟨b, ⟨active,?_⟩,?_⟩
  · intro i k eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    apply ht (f k) (show i ∈ fibre f (f k) by simp [fibre,e₁])
      (show k ∈ fibre f (f k) by simp [fibre])
    simpa only [b,e₁] using e₂
  · rw [cost_fibres,value_decomposition]
    refine sum_congr rfl fun j _ ↦ congrArg (_ + ·) ?_
    rw [ct j]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [b,(mem_filter.mp hi).2]

theorem routing_cost {T : ℝ} (hr : ∀ j, 0 ≤ M.r j) (deg : M.light T 2)
    {f : I → J} {b : I → Bool} (route : M.routing T f b) :
    M.totalHi - M.value f ≤ M.cost T f b := by
  rw [cost_fibres,value_decomposition]
  refine sum_le_sum fun j _ ↦ add_le_add le_rfl
    (M.price_lower (hr j) deg (M.fibre_sub route.1 j) b ?_)
  intro i hi k hk h
  exact route.2 (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) h)

omit [DecidableEq J] in
/-- At degree two, the threshold problem is equivalent to the existence of a full
two-slot bipartite matching of sufficient value. No numerical solver is assumed. -/
theorem two_slots {T : ℝ} (hr : ∀ j, 0 ≤ M.r j) (deg : M.light T 2)
    (pass : ℝ → Prop) (mono : Monotone pass) (bound : ∀ s, pass s → T ≤ s) :
    (∃ X, M.feasible X ∧ pass (M.score X)) ↔
      ∃ f b, M.routing T f b ∧ pass (M.totalHi - M.cost T f b) := by
  classical
  rw [M.active_assignment_iff hr mono bound]
  constructor
  · rintro ⟨f,h,good⟩
    obtain ⟨b,r,e⟩ := M.cheapest_slots deg h
    exact ⟨f,b,r,by simpa only [e,sub_sub_cancel] using good⟩
  · rintro ⟨f,b,r,good⟩
    exact ⟨f,r.1,mono (by linarith [M.routing_cost hr deg r]) good⟩

end Model
end MaxSim
