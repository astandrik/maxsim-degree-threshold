import MaxSim.Graph

/-! All legal colorings are isolated in the one-token neighborhood. -/
namespace MaxSim.Four
open SAT
variable {n m : ℕ} {A : CNF n m} {w : Wiring A} {b : Col A → Bool}

def chosen (A : CNF n m) (b : Col A → Bool) (r : Pos m) :=
  !b (mark A (.inl r) true)

theorem Rules.read (g : Rules A w b) (s : Port A) :
    (!b (mark A s true)) = chosen A b (owner A s) := by
  apply w.const (fun t ↦ !b (mark A t true)) _ s
  intro t ht
  simp only [Bool.not_eq_true'] at ht ⊢
  rcases g.prop t with a|a
  · simp [ht] at a
  · exact (g.link t).resolve_left (by simp [a])

theorem Rules.other (g : Rules A w b) (s : Port A) :
    b (mark A s false) = chosen A b (owner A s) := by
  have p := g.prop s
  have q := g.link s
  have a := g.read s
  have z := g.read (w.step s)
  rw [w.same] at z
  cases x : b (mark A s false) <;> cases y : chosen A b (owner A s) <;>
    simp_all

theorem Rules.avoid_all (g : Rules A w b) : free A (chosen A b) := by
  intro e
  have x := g.read (.inr (e,false))
  have y := g.read (.inr (e,true))
  simp only [owner,Bool.false_eq_true,↓reduceIte] at x y
  rw [← x,← y]
  simpa using g.avoid e

theorem Rules.forced (g : Rules A w b) {r : Pos m} (h : b (term A r) = false) :
    chosen A b r = true := by
  have z := g.other (.inl r)
  have u := g.connect r
  rw [z] at u
  exact u.resolve_left (by simp [h])

theorem Rules.sat (g : Rules A w b) : satisfiable A := by
  apply from_choices A g.avoid_all
  intro i
  obtain ⟨k,h⟩ := g.pick i
  exact ⟨k,g.forced h⟩

theorem Rules.one (g : Rules A w b) (i : Fin m) (k j : Fin 3)
    (h : b (term A (i,k)) = false) (u : b (term A (i,j)) = false) : k = j :=
  congrArg Prod.snd (unique A g.avoid_all (g.forced h) (g.forced u) (.inl rfl))

def assign (A : CNF n m) (f : Pos m → Bool) : Col A → Bool
  | .inl r => !f r
  | .inr (.inl (s,t)) => if t then !f (owner A s) else f (owner A s)
  | .inr (.inr (_,t)) => t

theorem existence (A : CNF n m) (w : Wiring A) :
    (∃ b, legal A w b) ↔ satisfiable A := by
  constructor
  · rintro ⟨c,h⟩
    exact ((legal_iff A w c).mp h).sat
  intro sat
  obtain ⟨f,a,p⟩ := (choices A).mpr sat
  refine ⟨assign A f,(legal_iff A w _).mpr ?_⟩
  constructor
  · intro s; simp [mark,assign]
  · intro r; simp [term,mark,assign,owner]
  · intro e; simpa [mark,assign,owner] using a e
  · simp [aux,assign]
  · intro i; simpa [term,assign] using p i
  · intro s; simp [mark,assign,w.same]
  · simp [aux,assign]

theorem Rules.pad_op (g : Rules A w b) (z : Ends A) :
    b (aux A z false) = !b (aux A z true) := by
  have h := g.complement z
  have k := g.pad z
  cases e : b (aux A z true) <;> simp_all

theorem isolated (p : Col A) {b' : Col A → Bool} (u : legal A w b) (v : legal A w b')
    (same : ∀ j, j ≠ p → b j = b' j) : b p = b' p := by
  have f := (legal_iff A w _).mp u
  have g := (legal_iff A w _).mp v
  rcases p with ⟨i,k⟩|⟨s,t⟩|⟨z,t⟩
  · change b (term A (i,k)) = b' (term A (i,k))
    have change : ∀ j, j ≠ k → b (term A (i,j)) = b' (term A (i,j)) :=
      fun j h ↦ same _ (by simp [term,h])
    obtain ⟨j,h⟩ := f.pick i
    obtain ⟨l,h'⟩ := g.pick i
    by_cases a : j = k
    · subst j
      by_cases c : l = k
      · subst l; exact h.trans h'.symm
      · exact (c (f.one i l k ((change l c).trans h') h)).elim
    have d := (change j a).symm.trans h
    cases r : b (term A (i,k)) <;> cases r' : b' (term A (i,k)) <;> try rfl
    · exact (a (f.one i j k h r)).elim
    · exact (a (g.one i j k d r')).elim
  · have q := (f.other s).trans (f.read s).symm
    have r := (g.other s).trans (g.read s).symm
    change b (mark A s t) = b' (mark A s t)
    cases t
    · rw [q,r,same _ (by simp [mark])]
    · have e := same (mark A s false) (by simp [mark])
      rw [q,r] at e
      simpa using e
  · change b (aux A z t) = b' (aux A z t)
    cases t
    · rw [f.pad_op,g.pad_op,same _ (by simp [aux])]
    · have e := same (aux A z false) (by simp [aux])
      rw [f.pad_op,g.pad_op] at e
      simpa using e

end MaxSim.Four
