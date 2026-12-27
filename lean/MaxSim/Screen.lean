import MaxSim.Order
import MaxSim.Budget

/-! The submitted input defines all of the graph, including its degrees. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m) (w : Wiring A)

local notation "M" => Fintype.card (Row A)
local notation "e" => eps M
local notation "g" => gap M

def param (i : Row A) := grid M (num A i)
theorem inside (i : Row A) : unitSeg (param A i) := node_bounds (num_lt A i)

def query (i : Row A) := arc (sign A i) (e * param A i)
def center (p : Col A) :=
  point e (param A (.inl (duo A p).1)) (param A (.inl (duo A p).2))
    (param A (.inr (single A w p)))

def model : Model (Row A) (Col A) Space where
  q := query A
  c := center A w
  r _ := 1/4

def cutoff := threshold (param A)

theorem unit (i : Row A) : ‖query A i‖ = 1 := arc_length _ _
theorem score_rival : ∑ i, ⟪query A i, rival (param A)⟫ = cutoff A :=
  rival_score _ _

variable [NeZero m]

theorem size_pos : 0 < M := Fintype.card_pos

theorem center_bound (p : Col A) : ‖center A w p‖ ≤ 1/4 :=
  point_norm (eps_range (size_pos A)) (inside _ _) (inside _ _) (inside _ _)

theorem opening (i k : Row A) : 1/4 < ⟪query A i,query A k⟫ :=
  acute _ _ (close (size_pos A) (inside A i)) (close (size_pos A) (inside A k))

theorem actual (i : Row A) (p : Col A) :
    let W := curve e (param A i)
    let u := (model A w).upper i p
    (p ∈ members A w i → u = W) ∧ (p ∉ members A w i → u ≤ W - g) := by
  change (_ → ⟪query A i,center A w p⟫ + 1/4 * ‖query A i‖ = _) ∧
    (_ → ⟪query A i,center A w p⟫ + 1/4 * ‖query A i‖ ≤ _)
  rw [unit,mul_one]
  have diff := deficit e (param A i) (inside A (.inl (duo A p).1))
    (inside A (.inl (duo A p).2)) (inside A (.inr (single A w p))) (sign A i)
  change curve e (param A i) - (⟪query A i,center A w p⟫ + 1/4) = _ at diff
  cases i with
  | inl k =>
    simp only [members,plus_link,sign,↓reduceIte] at diff ⊢
    constructor
    · intro h
      apply (sub_eq_zero.mp (diff.trans (hit M ?_))).symm
      rcases h with h|h
      · left; rw [h]
      · right; rw [h]
    · intro h
      have z := separated (size_pos A) (order_lt A (duo A p).1)
        (order_lt A (duo A p).2) (order_lt A k) (.inr (consecutive A p))
        (fun a ↦ h (.inl (order_inj A a))) (fun a ↦ h (.inr (order_inj A a)))
      exact le_sub_comm.mp (z.trans_eq diff.symm)
  | inr k =>
    simp only [members,minus_link,sign,Bool.false_eq_true,↓reduceIte] at diff ⊢
    constructor
    · intro h
      subst k
      exact (sub_eq_zero.mp (diff.trans (hit M (.inl rfl)))).symm
    · intro h
      have v : num A (.inr k) ≠ num A (.inr (single A w p)) :=
        fun a ↦ h (label_inj a)
      have z := separated (size_pos A) (num_lt A (.inr (single A w p)))
        (num_lt A (.inr (single A w p))) (num_lt A (.inr k)) (.inl rfl) v v
      exact le_sub_comm.mp (z.trans_eq diff.symm)

theorem best (i : Row A) : (model A w).rowHi i = curve e (param A i) := by
  obtain ⟨p,h⟩ := (rows A w i).1
  apply le_antisymm
  · apply sup'_le
    intro j _
    by_cases b : j ∈ members A w i
    · exact ((actual A w i j).1 b).le
    · exact ((actual A w i j).2 b).trans (sub_le_self _ (g_range (size_pos A)).1.le)
  · exact ((actual A w i p).1 h).symm.trans_le ((model A w).le_high i p)

theorem total : (model A w).totalHi = ideal (param A) := by
  simp only [Model.totalHi,ideal,best]

theorem screen (i : Row A) (p : Col A) :
    (model A w).edge (cutoff A) i p ↔ p ∈ members A w i := by
  rw [Model.edge,total,best,cutoff]
  obtain ⟨l,r⟩ := budget _ (inside A)
  have gp := (g_range (size_pos A)).1
  constructor
  · intro yes
    by_contra h
    linarith [(actual A w i p).2 h]
  · intro h
    rw [(actual A w i p).1 h]
    linarith

end MaxSim.Four
