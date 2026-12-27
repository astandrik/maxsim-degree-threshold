import MaxSim.CNF
import MaxSim.Realize
import MaxSim.Ranking

/-! The explicit reduction from raw three-literal clauses, with no incidence promises. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.SAT
open MaxSim.Frame
variable {n m : ℕ} (A : CNF n m)

def original? (j : Col n m) : Option (Fin m) :=
  if h : j.2.1.val < m then
    let d : Fin m := ⟨j.2.1.val,h⟩
    if ∃ k, A d k = (j.1,j.2.2) then some d else none
  else none

theorem orig_iff (j : Col n m) (d : Fin m) : original? A j = some d ↔ occurs A j d := by
  unfold original?
  split
  next h =>
    let a : Fin m := ⟨j.2.1.val,h⟩
    by_cases hd : a = d
    · subst d
      simp [occurs,a]
    · have ne : j.2.1.val ≠ d.val := fun e ↦ hd (Fin.ext e)
      simp [occurs,Fin.ext_iff,ne]
  next h =>
    have ne : j.2.1.val ≠ d.val := by omega
    simp [occurs,Fin.ext_iff,ne]

def median (j : Col n m) : Row n m :=
  match original? A j with
  | none => left j
  | some _ => right j

def finalRoot (j : Col n m) : Row n m :=
  match original? A j with
  | none => right j
  | some c => .inr c

def data : Frame (Row n m) (Col n m) where
  code := code
  valid i := by rw [card_row]; exact code_lt i
  inj := code_inj
  sign := sign
  a := left
  b := median A
  c := finalRoot A
  adjacent j := by
    unfold median
    cases h : original? A j with
    | none => exact .inl rfl
    | some c => exact .inr (consecutive ((orig_iff _ _ _).mp h))

theorem data_link (i : Row n m) (j : Col n m) : (data A).link i j ↔ hit A i j := by
  change i = left j ∨ i = median A j ∨ i = finalRoot A j ↔ _
  simp only [hit,← orig_iff,median,finalRoot]
  cases original? A j <;> simp

theorem data_paint : (data A).colourable ↔ satisfiable A := by
  rw [← covered_iff]
  unfold colourable cover
  simp only [data_link]
  rfl

theorem data_anchor : (data A).anchors := by
  have unique (j p : Col n m) (h : (data A).link (.inl p) j) :
      (sign (.inl p) = false ∧ .inl p = left j) ∨
      (sign (.inl p) = true ∧ .inl p = right j) := by
    rcases (data_link _ _ _).mp h with e|e|⟨_,e,_⟩
    · exact Or.inl ⟨by rw [e];rfl,e⟩
    · exact Or.inr ⟨by rw [e];rfl,e⟩
    · cases e
  refine ⟨Sum.inl,?_⟩
  intro j p q hp hq e
  change sign (.inl p) = sign (.inl q) at e
  rcases unique j p hp with ⟨ep,hp'⟩|⟨ep,hp'⟩ <;>
    rcases unique j q hq with ⟨eq,hq'⟩|⟨eq,hq'⟩
  · exact Sum.inl.inj (hp'.trans hq'.symm)
  · simp [ep,eq] at e
  · simp [ep,eq] at e
  · exact Sum.inl.inj (hp'.trans hq'.symm)

theorem active_iff (i : Row n m) (j : Col n m) :
    (data A).model.edge (barrier (Row n m)) i j ↔ hit A i j := by
  have all (l : Row n m) : ∃ p, (data A).link l p := by
    simp only [data_link]
    exact has_row A l
  exact ((data A).edge_exact all i j).trans (data_link A i j)

theorem degree : (data A).model.light (barrier (Row n m)) 3 := by
  intro j
  have eq : (data A).model.neighbours (barrier (Row n m)) j = entries A j := by
    ext i
    rw [Model.mem_neighbours,active_iff,entries_iff]
  rw [eq]
  exact degree_three A j

/-- The SAT equivalence is over actual real completions of six-dimensional balls. -/
theorem decision :
    (∃ X, (data A).model.feasible X ∧ barrier (Row n m) ≤ (data A).model.score X) ↔
      satisfiable A := (data A).win_iff.trans (data_paint A)

/-- The same gap remains if the tie convention is reversed. -/
theorem robust_yes (hs : satisfiable A) :
    ∃ X, (data A).model.feasible X ∧
      barrier (Row n m) + gap (Row n m)/4 < (data A).model.score X :=
  (data A).complete ((data_paint A).mpr hs)

theorem robust_no (hs : ¬satisfiable A) {X : Col n m → V}
    (ok : (data A).model.feasible X) :
    (data A).model.score X < barrier (Row n m) - gap (Row n m)/4 :=
  lt_of_not_ge (fun h ↦ hs ((data_paint A).mp ((data A).sound ok h)))

/-- Pinning any token at its centre rules out all high completions. -/
theorem kills (j : Col n m) {X : Col n m → V}
    (ok : (data A).model.feasible X) (z : X j = (data A).model.c j) :
    (data A).model.score X < barrier (Row n m) - gap (Row n m)/4 :=
  (data A).reset (data_anchor A) ok j z

theorem pivotal (j : Col n m) : (data A).idPivot j ↔ satisfiable A :=
  ((data A).id_iff (data_anchor A) j).trans (data_paint A)

theorem mustRead (j : Col n m) :
    (data A).model.needed (fun s ↦ barrier (Row n m) ≤ s) j ↔ satisfiable A :=
  ((data A).needed_iff (data_anchor A) j).trans (data_paint A)

end MaxSim.SAT
