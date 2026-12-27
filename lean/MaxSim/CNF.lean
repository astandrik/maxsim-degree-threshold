import MaxSim.Setup

/-! An explicit polynomial-size transformation of a three-literal CNF instance.
Each occurrence slot has positive and negative columns. The final pair is a spacer. -/
open Finset
namespace MaxSim
namespace SAT

variable {n m : ℕ}

/-- Variable count n+1 avoids the empty type, m clauses, exactly three signed entries.
True means a positive literal. Repetitions and tautologies are allowed. -/
abbrev CNF (n m : ℕ) := Fin m → Fin 3 → Fin (n+1) × Bool

def satisfiable (A : CNF n m) : Prop :=
  ∃ x : Fin (n+1) → Bool, ∀ i, ∃ k, x (A i k).1 = (A i k).2

abbrev Col (n m : ℕ) := Fin (n+1) × Fin (m+1) × Bool
abbrev Row (n m : ℕ) := Col n m ⊕ Fin m

def next (t : Fin (m+1)) : Fin (m+1) :=
  if h : t.val < m then ⟨t.val+1,by omega⟩ else 0

def neg (v : Fin (n+1)) (t : Fin (m+1)) : Row n m := .inl (v,t,false)
def pos (v : Fin (n+1)) (t : Fin (m+1)) : Row n m := .inl (v,t,true)

def sign : Row n m → Bool
  | .inl (_,_,b) => b
  | .inr _ => true

def left (j : Col n m) : Row n m := neg j.1 j.2.1
def right (j : Col n m) : Row n m :=
  pos j.1 (if j.2.2 then j.2.1 else next j.2.1)

def occurs (A : CNF n m) (j : Col n m) (c : Fin m) : Prop :=
  j.2.1 = c.castSucc ∧ ∃ k, A c k = (j.1, j.2.2)

def hit (A : CNF n m) (i : Row n m) (j : Col n m) : Prop :=
  i = left j ∨ i = right j ∨ ∃ c, i = .inr c ∧ occurs A j c

def cover (A : CNF n m) (b : Col n m → Bool) : Prop :=
  ∀ i, ∃ j, hit A i j ∧ b j = sign i

theorem occ_unique {A : CNF n m} {j : Col n m} {c d : Fin m}
    (h : occurs A j c) (g : occurs A j d) : c = d :=
  Fin.ext (congrArg (@Fin.val (m+1)) (h.1.symm.trans g.1))

theorem prev (t : Fin (m+1)) : ∃ u, next u = t := by
  by_cases h : t.val = 0
  · refine ⟨Fin.last m, ?_⟩
    apply Fin.ext
    simp [next,h]
  · let u : Fin (m+1) := ⟨t.val - 1, by omega⟩
    have lt : u.val < m := by dsimp [u]; omega
    refine ⟨u, ?_⟩
    apply Fin.ext
    rw [next,dite_eq_left lt]
    dsimp [u]
    omega

theorem next_inj : Function.Injective (next (m := m)) := by
  intro t u e
  apply Fin.ext
  unfold next at e
  split at e <;> split at e <;> apply_fun Fin.val at e <;> simp at e <;> omega

theorem cycle_const (P : Fin (m+1) → Bool)
    (step : ∀ t, P t = true → P (next t) = true) (t : Fin (m+1)) :
    P t = P 0 := by
  have run (i j : Fin (m+1)) (le : i.val ≤ j.val) (hi : P i = true) : P j = true := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      rwa [this]
    | succ d ih =>
      let k : Fin (m+1) := ⟨i.val+d,by omega⟩
      have lt : k.val < m := by dsimp [k]; omega
      have hn : next k = j := by
        apply Fin.ext
        rw [next,dite_eq_left lt]
        dsimp [k]
        omega
      rw [← hn]
      exact step k (ih k rfl)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have h' := step (Fin.last m) (run t _ (by simp; omega) h)
    simpa [next] using h'
  · exact run _ t (by simp)

theorem hit_neg {A : CNF n m} {v : Fin (n+1)} {t : Fin (m+1)} {j : Col n m}
    (h : hit A (neg v t) j) : j = (v,t,true) ∨ j = (v,t,false) := by
  obtain ⟨w,u,a⟩ := j
  rcases h with h|h|⟨_,h,_⟩
  · simp [left,neg] at h
    obtain ⟨rfl,rfl⟩ := h
    cases a <;> simp
  · simp [neg,right,pos] at h
  · cases h

theorem hit_pos {A : CNF n m} {v : Fin (n+1)} {t : Fin (m+1)} {j : Col n m}
    (h : hit A (pos v (next t)) j) : j = (v,next t,true) ∨ j = (v,t,false) := by
  obtain ⟨w,u,a⟩ := j
  rcases h with h|h|⟨_,h,_⟩
  · simp [pos,left,neg] at h
  · cases a
    · simp [pos,right] at h
      exact Or.inr (by rw [h.1, next_inj h.2])
    · simp [pos,right] at h
      exact Or.inl (by rw [h.1,h.2])
  · cases h

theorem hit_orig {A : CNF n m} {i : Fin m} {j : Col n m}
    (h : hit A (.inr i) j) : occurs A j i := by
  rcases h with h|h|⟨k,h,occ⟩
  · cases h
  · cases h
  · exact Sum.inr.inj h ▸ occ

theorem encode {A : CNF n m} (sat : satisfiable A) : ∃ b, cover A b := by
  obtain ⟨x,hx⟩ := sat
  let b : Col n m → Bool := fun j ↦ decide (x j.1 = j.2.2)
  refine ⟨b,?_⟩
  rintro (⟨v,t,(_|_)⟩|c)
  · refine ⟨(v,t,!(x v)), Or.inl rfl,?_⟩
    simp [b,sign]
  · cases h : x v
    · obtain ⟨u,hu⟩ := prev t
      refine ⟨(v,u,false),Or.inr (Or.inl ?_),?_⟩
      · simp [right,pos,hu]
      · simp [b,h,sign]
    · exact ⟨(v,t,true),Or.inr (Or.inl rfl),by simp [b,sign,h]⟩
  · obtain ⟨k,hk⟩ := hx c
    refine ⟨((A c k).1,c.castSucc,(A c k).2),Or.inr (Or.inr ⟨c,rfl,rfl,k,?_⟩),?_⟩
    · rfl
    · simp [b,sign,hk]

theorem decode {A : CNF n m} {b : Col n m → Bool} (h : cover A b) : satisfiable A := by
  have excl (v : Fin (n+1)) (t : Fin (m+1)) (hp : b (v,t,true) = true) :
      b (v,t,false) = false := by
    obtain ⟨j,g,hj⟩ := h (neg v t)
    change b j = false at hj
    rcases hit_neg g with rfl|rfl
    · simp [hp] at hj
    · exact hj
  have step (v : Fin (n+1)) (t : Fin (m+1)) (hp : b (v,t,true) = true) :
      b (v,next t,true) = true := by
    obtain ⟨j,g,hj⟩ := h (pos v (next t))
    change b j = true at hj
    rcases hit_pos g with rfl|rfl
    · exact hj
    · simp [excl v t hp] at hj
  let x := fun v ↦ b (v,0,true)
  have const (v : Fin (n+1)) (t : Fin (m+1)) : b (v,t,true) = x v :=
    cycle_const (fun z ↦ b (v,z,true)) (step v) t
  refine ⟨x,?_⟩
  intro i
  obtain ⟨⟨v,t,s⟩,g,hj⟩ := h (.inr i)
  obtain ⟨_,k,hk⟩ := hit_orig g
  change b (v,t,s) = true at hj
  refine ⟨k,?_⟩
  rw [hk]
  change x v = s
  rw [← const v t]
  cases s
  · cases eq : b (v,t,true)
    · rfl
    · simp [excl v t eq] at hj
  · exact hj

theorem covered_iff (A : CNF n m) : (∃ b, cover A b) ↔ satisfiable A :=
  ⟨fun ⟨_,h⟩ ↦ decode h,encode⟩

theorem has_row (A : CNF n m) (i : Row n m) : ∃ j, hit A i j := by
  rcases i with ⟨v,t,_|_⟩|c
  · exact ⟨(v,t,true),Or.inl rfl⟩
  · exact ⟨(v,t,true),Or.inr (Or.inl rfl)⟩
  · exact ⟨((A c 0).1,c.castSucc,(A c 0).2),Or.inr (Or.inr ⟨c,rfl,rfl,0,by simp⟩)⟩

noncomputable def entries (A : CNF n m) (j : Col n m) : Finset (Row n m) := by
  classical
  exact univ.filter fun i ↦ hit A i j

theorem entries_iff (A : CNF n m) (i : Row n m) (j : Col n m) :
    i ∈ entries A j ↔ hit A i j := by simp [entries]

theorem degree_three (A : CNF n m) (j : Col n m) : #(entries A j) ≤ 3 := by
  by_cases e : ∃ c, occurs A j c
  · obtain ⟨a,ha⟩ := e
    have le : entries A j ⊆ insert (.inr a) {left j,right j} := by
      intro i hi
      rcases (entries_iff A i j).mp hi with h|h|⟨c,h,hc⟩
      · simp [h]
      · simp [h]
      · simp [h,occ_unique hc ha]
    exact (card_le_card le).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ card_le_two))
  · have le : entries A j ⊆ {left j,right j} := by
      intro i hi
      rcases (entries_iff A i j).mp hi with h|h|⟨c,_,hc⟩
      · simp [h]
      · simp [h]
      · exact (e ⟨c,hc⟩).elim
    exact ((card_le_card le).trans card_le_two).trans (by decide)

/-- Numbering of rows. First the paired link rows, followed by all original clauses. -/
def count (n m : ℕ) : ℕ := 2*((n+1)*(m+1)) + m

def code : Row n m → ℕ
  | .inl (v,t,b) => 2 * (v.val * (m+1) + t.val) + (if b then 0 else 1)
  | .inr c => 2 * ((n+1)*(m+1)) + c.val

theorem card_row (n m : ℕ) : Fintype.card (Row n m) = count n m := by
  simp [Row,Col,count,Fintype.card_sum,Fintype.card_prod]
  ring

theorem count_ge (n m : ℕ) : 2 ≤ count n m := by
  unfold count
  have : 0 < (n+1)*(m+1) := by positivity
  omega

theorem slot_lt (v : Fin (n+1)) (t : Fin (m+1)) :
    v.val * (m+1) + t.val < (n+1)*(m+1) := by
  have h := Nat.mul_le_mul_right (m+1) v.isLt
  rw [Nat.succ_mul] at h
  omega

theorem code_lt (i : Row n m) : code i < count n m := by
  unfold count
  rcases i with ⟨v,t,b⟩|c
  · have := slot_lt v t
    simp only [code]
    split <;> omega
  · simp only [code]; omega

theorem code_inj : Function.Injective (code (n := n) (m := m)) := by
  have inj (v w : Fin (n+1)) (t u : Fin (m+1))
      (e : v.val*(m+1) + t.val = w.val*(m+1) + u.val) : v = w := by
    apply Fin.ext
    rcases lt_trichotomy v.val w.val with h|h|h
    · have hh := Nat.mul_le_mul_right (m+1) h
      rw [Nat.succ_mul] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_right (m+1) h
      rw [Nat.succ_mul] at hh
      omega
  rintro (⟨v,t,b⟩|c) (⟨w,u,a⟩|d) eq
  · simp only [code] at eq
    have vw := inj v w t u (by split_ifs at eq <;> omega)
    subst w
    have tu : t = u := Fin.ext (by split_ifs at eq <;> omega)
    subst u
    cases b <;> cases a <;> simp_all
  · have := slot_lt v t
    simp only [code] at eq
    split at eq <;> omega
  · have := slot_lt w u
    simp only [code] at eq
    split at eq <;> omega
  · simp [code] at eq
    rw [Fin.ext eq]

theorem consecutive {A : CNF n m} {j : Col n m} {c : Fin m} (h : occurs A j c) :
    code (left j) + 1 = code (right j) ∨ code (right j) + 1 = code (left j) := by
  obtain ⟨v,t,b⟩ := j
  have ht : t.val < m := by
    have eq : t = c.castSucc := h.1
    rw [eq]; exact c.isLt
  cases b <;> simp [code,left,right,pos,neg,next,ht]
  omega

end SAT
end MaxSim
