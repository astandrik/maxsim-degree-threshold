import MaxSim.Ring

/-! Positive rows follow short paths. Negative rows form a partition. -/
open Finset
noncomputable section
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m)

abbrev Col := Pos m ⊕ (Port A × Bool) ⊕ Ends A × Bool
abbrev Plus := Port A ⊕ Block A ⊕ Ends A × Bool
abbrev Minus := Fin m ⊕ Port A ⊕ Ends A
abbrev Row := Plus A ⊕ Minus A

instance colEq : DecidableEq (Col A) := Classical.typeDecidableEq _

def term (v : Pos m) : Col A := .inl v
def mark (s : Port A) (b : Bool) : Col A := .inr (.inl (s,b))
def aux (e : Ends A) (b : Bool) : Col A := .inr (.inr (e,b))

def endpoint : Ends A → Col A
  | (.inl r,b) => if b then mark A (.inl r) true else term A r
  | (.inr e,b) => mark A (.inr (e,b)) false

/-- Each path has propagation rows, a middle edge and two end gadgets. -/
def positive : Plus A → Finset (Col A)
  | .inl s => {mark A s true,mark A s false}
  | .inr (.inl (.inl r)) => {term A r,mark A (.inl r) false}
  | .inr (.inl (.inr e)) => {mark A (.inr (e,false)) true,mark A (.inr (e,true)) true}
  | .inr (.inr (e,false)) => {aux A e false,aux A e true}
  | .inr (.inr (e,true)) => {aux A e false,aux A e true,endpoint A e}

def negative (w : Wiring A) : Minus A → Finset (Col A)
  | .inl i => {term A (i,0),term A (i,1),term A (i,2)}
  | .inr (.inl s) => {mark A s false,mark A (w.step s) true}
  | .inr (.inr e) => {aux A e false,aux A e true}

def members (w : Wiring A) : Row A → Finset (Col A)
  | .inl i => positive A i
  | .inr i => negative A w i

def sign : Row A → Bool
  | .inl _ => true
  | .inr _ => false

def legal (w : Wiring A) (b : Col A → Bool) :=
  ∀ i, ∃ p ∈ members A w i, b p = sign A i

theorem rows (w : Wiring A) (i : Row A) : (members A w i).Nonempty ∧
    #(members A w i) ≤ 3 := by
  have pair (a b : Col A) : ({a,b} : Finset _).Nonempty ∧ #({a,b} : Finset _) ≤ 3 := by
    refine ⟨⟨a,by simp⟩,?_⟩
    have h := card_insert_le a ({b} : Finset _)
    rw [card_singleton] at h
    omega
  have triple (a b c : Col A) :
      ({a,b,c} : Finset _).Nonempty ∧ #({a,b,c} : Finset _) ≤ 3 := by
    refine ⟨⟨a,by simp⟩,?_⟩
    have h := card_insert_le a ({b,c} : Finset _)
    have g := card_insert_le b ({c} : Finset _)
    rw [card_singleton] at g
    omega
  rcases i with (s|((p|e)|⟨z,h⟩))|(k|v|f)
  · exact pair _ _
  · exact pair _ _
  · exact pair _ _
  · cases h
    · exact pair _ _
    · exact triple _ _ _
  · exact triple _ _ _
  · exact pair _ _
  · exact pair _ _

structure Rules (w : Wiring A) (b : Col A → Bool) : Prop where
  prop (s : Port A) : b (mark A s true) = true ∨ b (mark A s false) = true
  connect (r : Pos m) : b (term A r) = true ∨ b (mark A (.inl r) false) = true
  avoid (e : Edge A) : b (mark A (.inr (e,false)) true) = true ∨
    b (mark A (.inr (e,true)) true) = true
  pad (z : Ends A) : b (aux A z false) = true ∨ b (aux A z true) = true
  pick (i : Fin m) : ∃ k, b (term A (i,k)) = false
  link (s : Port A) : b (mark A s false) = false ∨ b (mark A (w.step s) true) = false
  complement (z : Ends A) : b (aux A z false) = false ∨ b (aux A z true) = false

theorem legal_iff (w : Wiring A) (b : Col A → Bool) : legal A w b ↔ Rules A w b := by
  have three (i : Fin m) : (∃ k, b (term A (i,k)) = false) ↔
      b (term A (i,0)) = false ∨ b (term A (i,1)) = false ∨ b (term A (i,2)) = false := by
    constructor
    · rintro ⟨k,h⟩
      fin_cases k <;> simp at h <;> simp [h]
    · rintro (h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  constructor
  · intro h
    refine ⟨fun s ↦ ?_,fun r ↦ ?_,fun e ↦ ?_,fun z ↦ ?_,fun i ↦ (three i).mpr ?_,
      fun s ↦ ?_, fun z ↦ ?_⟩
    · simpa [members,positive,sign] using h (.inl (.inl s))
    · simpa [members,positive,sign] using h (.inl (.inr (.inl (.inl r))))
    · simpa [members,positive,sign] using h (.inl (.inr (.inl (.inr e))))
    · simpa [members,positive,sign] using h (.inl (.inr (.inr (z,false))))
    · simpa [members,negative,sign] using h (.inr (.inl i))
    · simpa [members,negative,sign] using h (.inr (.inr (.inl s)))
    · simpa [members,negative,sign] using h (.inr (.inr (.inr z)))
  · rintro h ((s|((p|e)|⟨z,x⟩))|(k|v|f))
    · simpa [members,positive,sign] using h.prop s
    · simpa [members,positive,sign] using h.connect p
    · simpa [members,positive,sign] using h.avoid e
    · cases x
      · simpa [members,positive,sign] using h.pad z
      · simp [members,positive,sign]
        rcases h.pad z with a|a
        · exact .inl a
        · exact .inr (.inl a)
    · simpa [members,negative,sign] using (three k).mp (h.pick k)
    · simpa [members,negative,sign] using h.link v
    · simpa [members,negative,sign] using h.complement f

end MaxSim.Four
