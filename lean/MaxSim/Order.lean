import MaxSim.Incidence

/-! Seven indices suffice per path. The sixth index is the last one for a terminal path.
Gaps between different paths are harmless. -/
namespace MaxSim.Four
open Finset
variable {n m : ℕ} (A : SAT.CNF n m)

def place : Plus A → Block A × ℕ
  | .inl (.inl v) => (.inl v,3)
  | .inl (.inr (e,t)) => (.inr e,if t then 4 else 2)
  | .inr (.inl b) => (b,if b.isLeft then 2 else 3)
  | .inr (.inr ((b,h),k)) =>
    (b,if h then (if b.isLeft then 4 else 5) + (if k then 0 else 1) else (if k then 1 else 0))

def decode : Block A × ℕ → Plus A
  | (b,0) => rim A (b,false) false
  | (b,1) => rim A (b,false) true
  | (.inl v,2) => mid A (.inl v)
  | (.inl v,3) => .inl (.inl v)
  | (.inl v,4) => rim A (.inl v,true) true
  | (.inr e,2) => .inl (.inr (e,false))
  | (.inr e,3) => mid A (.inr e)
  | (.inr e,4) => .inl (.inr (e,true))
  | (.inr e,5) => rim A (.inr e,true) true
  | (b,_) => rim A (b,true) false

theorem place_ok (i : Plus A) : decode A (place A i) = i ∧ (place A i).2 < 7 := by
  rcases i with (v|⟨e,t⟩)|((r|u)|⟨⟨b|a,h⟩,k⟩)
  all_goals try cases t
  all_goals try cases h
  all_goals try cases k
  all_goals exact ⟨rfl,by simp [place]⟩

theorem number_rows : Fintype.card (Row A) =
    11 * Fintype.card (Edge A) + 9 * Fintype.card (Pos m) + m := by
  simp only [Row,Plus,Minus,Port,Ends,Block,Pos,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  omega

theorem number_cols : Fintype.card (Col A) =
    8 * Fintype.card (Edge A) + 7 * Fintype.card (Pos m) := by
  simp only [Col,Port,Ends,Block,Pos,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

def prior {α : Type} [Fintype α] [Encodable α] (x : α) : Finset α :=
  univ.filter fun y ↦ Encodable.encode y < Encodable.encode x

def label {α : Type} [Fintype α] [Encodable α] (x : α) := #(prior x)

theorem label_strict {α : Type} [Fintype α] [Encodable α] {x y : α}
    (h : Encodable.encode x < Encodable.encode y) : label x < label y := by
  apply card_lt_card
  constructor
  · intro z a
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp a).2 h⟩
  · intro g
    have bad : x ∈ prior x := g (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (lt_irrefl _) (mem_filter.mp bad).2

theorem label_inj {α : Type} [Fintype α] [Encodable α] :
    Function.Injective (label (α := α)) := by
  intro x y h
  rcases lt_trichotomy (Encodable.encode x) (Encodable.encode y) with l|q|r
  · exact ((label_strict l).ne h).elim
  · exact Encodable.encode_injective q
  · exact ((label_strict r).ne h.symm).elim

theorem label_lt {α : Type} [Fintype α] [Encodable α] (x : α) :
    label x < Fintype.card α := by
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun h ↦ (lt_irrefl _) (mem_filter.mp (h (mem_univ x))).2⟩

def order (i : Plus A) := 7 * label (place A i).1 + (place A i).2

theorem order_inj : Function.Injective (order A) := by
  intro i j h
  obtain ⟨a,b⟩ := place_ok A i
  obtain ⟨c,d⟩ := place_ok A j
  unfold order at h
  have z : place A i = place A j := Prod.ext (label_inj (by omega)) (by omega)
  exact a.symm.trans ((congrArg (decode A) z).trans c)

theorem order_lt (i : Plus A) : order A i < Fintype.card (Row A) := by
  have l := label_lt (place A i).1
  simp only [Block,Fintype.card_sum] at l
  have h := (place_ok A i).2
  rw [number_rows]
  unfold order
  omega

theorem consecutive (j : Col A) :
    order A (duo A j).2 = order A (duo A j).1 + 1 := by
  rcases j with r|⟨v|⟨e,b⟩,t⟩|⟨⟨u|a,h⟩,d⟩
  all_goals try cases b
  all_goals try cases t
  all_goals try cases h
  all_goals rfl

def num : Row A → ℕ
  | .inl i => order A i
  | .inr i => label i

theorem num_lt (i : Row A) : num A i < Fintype.card (Row A) := by
  cases i with
  | inl i => exact order_lt A i
  | inr i =>
    have h := label_lt i
    change label i < Fintype.card (Plus A ⊕ Minus A)
    rw [Fintype.card_sum]
    exact h.trans_le (Nat.le_add_left _ _)

theorem sep {i k : Row A} (hs : sign A i = sign A k) (h : num A i = num A k) : i = k := by
  rcases i with i|i <;> rcases k with k|k
  · exact congrArg Sum.inl (order_inj A h)
  · cases hs
  · cases hs
  · exact congrArg Sum.inr (label_inj h)

end MaxSim.Four
