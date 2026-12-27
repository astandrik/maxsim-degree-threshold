import MaxSim.Packets

/-! End-to-end four-dimensional theorem. No graph, numerical promise,
preselected assignment or realization is an input to the statement. -/
open Finset RealInnerProductSpace
open scoped Classical
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} [NeZero m] (A : SAT.CNF n m)
local notation "M" => Fintype.card (Row A)

def inputQ (i : Row A) := emitQ M (num A i + 1) (sign A i)
def inputC (w : Wiring A) (j : Col A) := emitC M
  (num A (.inl (duo A j).1) + 1) (num A (.inl (duo A j).2) + 1)
  (num A (.inr (single A w j)) + 1)
def inputY := emitY M (squares (num A))

theorem height_query (i : Row A) : Represents M (inputQ A i) (query A i) :=
  query_packet (size_pos A) _ (num_lt A i) _

theorem height_center (w : Wiring A) (p : Col A) :
    Represents M (inputC A w p) (center A w p) :=
  point_packet (size_pos A) (num_lt A _) (num_lt A _) (num_lt A _)

theorem height_rival : Represents M (inputY A) (rival (param A)) :=
  rival_packet (num A) (num_lt A)

theorem four_reduction :
    let w := wire A
    let P := model A w
    let count := Fintype.card (Row A)
    let t := ∑ i, ⟪P.q i,rival (param A)⟫
    let δ := 1/(131072*(count:ℝ)^5)
    count = 11*Fintype.card (Edge A) + 9*Fintype.card (Pos m) + m ∧
    Fintype.card (Col A) = 8*Fintype.card (Edge A) + 7*Fintype.card (Pos m) ∧
    0 < δ ∧
    (∀ i, ‖P.q i‖ = 1 ∧ Represents count (inputQ A i) (P.q i)) ∧
    (∀ i k, 1/4 < ⟪P.q i,P.q k⟫) ∧
    (∀ j, P.r j = 1/4 ∧ ‖P.c j‖ ≤ 1/4 ∧ Represents count (inputC A w j) (P.c j)) ∧
    (‖rival (param A)‖ ≤ 1 ∧ Represents count (inputY A) (rival (param A))) ∧
    (∀ i, #(univ.filter fun j ↦ P.edge t i j) ≤ 3) ∧
    (∀ j, #(univ.filter fun i ↦ P.edge t i j) = 3) ∧
    (∀ i j, P.edge t i j ↔ j ∈ members A w i) ∧
    (∀ i j, binEdge A w i j ↔ P.edge t i j) ∧
    (SAT.satisfiable A → ∃ b, P.feasible (two A w b) ∧ t+δ < P.score (two A w b)) ∧
    (¬SAT.satisfiable A → ∀ X, P.feasible X → P.score X < t-δ) ∧
    (∀ X, P.feasible X → ∀ j, X j = P.c j → P.score X < t-δ) ∧
    (∀ b, t ≤ P.score (two A w b) ↔ legal A w b) ∧
    (∀ j b d, t ≤ P.score (two A w b) →
      (∀ k, k ≠ j → b k = d k) → b j ≠ d j → P.score (two A w d) < t-δ) := by
  dsimp only
  have ht : (∑ i, ⟪(model A (wire A)).q i,rival (param A)⟫) = cutoff A := score_rival A
  rw [ht,← g_closed]
  have pos := (g_range (size_pos A)).1
  refine ⟨number_rows A,number_cols A,by positivity,fun i ↦ ⟨unit A i,height_query A i⟩,
    opening A,fun j ↦ ⟨rfl,center_bound A _ j,height_center A _ j⟩,
    ⟨rival_norm _ (inside A),height_rival A⟩,row_degree A _,column_degree A _,
    screen A _,same_screen A _,?_,?_,?_,?_,flip_loses A _⟩
  · intro h
    obtain ⟨b,u⟩ := (existence A (wire A)).mpr h
    exact ⟨b,two_ok A _ b,yes A _ u⟩
  · exact fun h X hx ↦ no A _ hx h
  · exact fun X hx j hj ↦ reset A _ hx j hj
  · intro b
    constructor
    · exact fun h ↦ binary_necessary A _ b ((sub_le_self _ (by positivity)).trans h)
    · intro h
      exact (le_add_of_nonneg_right (by positivity)).trans (yes A _ h).le

end MaxSim.Four
