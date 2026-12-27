import MaxSim.CNF

/-! One consistent choice of literal position from every clause.
Edges are genuine conflicts, counted once even when two reasons apply. -/
namespace MaxSim.Four
open SAT
variable {n m : ℕ}

abbrev Pos (m : ℕ) := Fin m × Fin 3

def ix (v : Pos m) := v.1.val * 3 + v.2.val

theorem ix_inj : Function.Injective (ix (m := m)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [ix] at h
  have := b.isLt
  have := d.isLt
  congr 1 <;> apply Fin.ext <;> omega

variable (A : CNF n m)

def lit (u : Pos m) := A u.1 u.2

def clash (u v : Pos m) : Prop :=
  u.1 = v.1 ∨ ((lit A u).1 = (lit A v).1 ∧ (lit A u).2 ≠ (lit A v).2)

instance clashDec (u v : Pos m) : Decidable (clash A u v) := by unfold clash; infer_instance

abbrev Edge := {p : Pos m × Pos m // ix p.1 < ix p.2 ∧ clash A p.1 p.2}

def free (b : Pos m → Bool) : Prop :=
  ∀ e : Edge A, b e.val.1 = false ∨ b e.val.2 = false

def full (b : Pos m → Bool) : Prop := ∀ i, ∃ k, b (i,k) = true

theorem unique {b : Pos m → Bool} (g : free A b) {u v : Pos m}
    (a : b u = true) (d : b v = true) (h : clash A u v) : u = v := by
  rcases lt_trichotomy (ix u) (ix v) with lt|eq|gt
  · have t := g ⟨(u,v),lt,h⟩
    simp [a,d] at t
  · exact ix_inj eq
  · have r : clash A v u := h.imp Eq.symm (fun z ↦ ⟨z.1.symm,Ne.symm z.2⟩)
    have t := g ⟨(v,u),gt,r⟩
    simp [a,d] at t

theorem from_choices {b : Pos m → Bool} (g : free A b) (c : full b) : satisfiable A := by
  classical
  let x (a : Fin (n+1)) := decide (∃ u, b u = true ∧ lit A u = (a,true))
  refine ⟨x,fun i ↦ ?_⟩
  obtain ⟨k,bk⟩ := c i
  refine ⟨k,?_⟩
  change x (lit A (i,k)).1 = (lit A (i,k)).2
  cases e : lit A (i,k) with
  | mk a s =>
    cases s with
    | true => exact decide_eq_true ⟨(i,k),bk,e⟩
    | false =>
      apply decide_eq_false
      rintro ⟨u,hu,w⟩
      have z := unique A g hu bk (.inr (by simp [w,e]))
      rw [z,e] at w
      cases w

theorem choices : (∃ b, free A b ∧ full b) ↔ satisfiable A := by
  constructor
  · rintro ⟨b,g,c⟩
    exact from_choices A g c
  rintro ⟨x,h⟩
  choose k hk using h
  let b (u : Pos m) := decide (k u.1 = u.2)
  have ok (u : Pos m) (y : b u = true) : x (lit A u).1 = (lit A u).2 := by
    have e : k u.1 = u.2 := of_decide_eq_true y
    simpa only [e,lit] using hk u.1
  refine ⟨b,?_,fun i ↦ ⟨k i,by simp [b]⟩⟩
  rintro ⟨⟨u,v⟩,lt,cv⟩
  change b u = false ∨ b v = false
  by_cases hu : b u = true
  · by_cases hv : b v = true
    · exfalso
      rcases cv with c|⟨c,d⟩
      · have hk1 : k u.1 = u.2 := of_decide_eq_true hu
        have hk2 : k v.1 = v.2 := of_decide_eq_true hv
        have eql : u = v := Prod.ext c ((hk1.symm.trans (congrArg k c)).trans hk2)
        exact (lt_irrefl _ ((congrArg ix eql) ▸ lt : ix v < ix v))
      · apply d
        exact (ok u hu).symm.trans ((congrArg x c).trans (ok v hv))
    · simp [hv]
  · simp [hu]

end MaxSim.Four
