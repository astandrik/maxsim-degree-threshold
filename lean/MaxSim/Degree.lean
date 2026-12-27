import MaxSim.Screen

/-! The promised sparsity is a property of the numerical input. -/
open Finset RealInnerProductSpace
open scoped Classical
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} [NeZero m] (A : SAT.CNF n m) (w : Wiring A)

theorem row_degree (i : Row A) :
    #(univ.filter fun p ↦ (model A w).edge (cutoff A) i p) ≤ 3 := by
  have h : (univ.filter fun p ↦ (model A w).edge (cutoff A) i p) = members A w i := by
    ext p
    simp only [mem_filter,mem_univ,true_and,screen]
  rw [h]
  exact (rows A w i).2

theorem column_degree (p : Col A) :
    #(univ.filter fun i ↦ (model A w).edge (cutoff A) i p) = 3 := by
  have disjoint : (duo A p).1 ≠ (duo A p).2 := by
    intro h
    have k := consecutive A p
    rw [h] at k
    omega
  have h : (univ.filter fun i ↦ (model A w).edge (cutoff A) i p) =
      ({.inl (duo A p).1,.inl (duo A p).2,.inr (single A w p)} : Finset (Row A)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,screen,mem_insert,mem_singleton]
    cases i <;> simp [members,plus_link,minus_link]
  rw [h]
  simp [disjoint]

end MaxSim.Four
