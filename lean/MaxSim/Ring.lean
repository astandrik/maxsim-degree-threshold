import MaxSim.Choices

/-! A cyclic order on the ports at each literal position. -/
open Finset
namespace MaxSim.Four
variable {V S : Type} [Fintype S]

theorem periodic (e : Equiv.Perm S) (b : S → Bool)
    (rise : ∀ t, b t = true → b (e t) = true) : ∀ t, b (e t) = b t := by
  let f (x : S) : ℕ := if b x then 1 else 0
  have le (x : S) (_ : x ∈ univ) : f x ≤ f (e x) := by
    by_cases a : b x = true
    · simp [f,a,rise x a]
    · simp [f,a]
  have eq := (sum_eq_sum_iff_of_le le).mp (Equiv.sum_comp e f).symm
  intro t
  have v := eq t (mem_univ _)
  cases a : b t <;> cases z : b (e t) <;> simp [f,a,z] at v ⊢

abbrev enumOrder (S : Type) [Encodable S] : LinearOrder S :=
  LinearOrder.lift' Encodable.encode Encodable.encode_injective

def enumAll (S : Type) [Fintype S] [Encodable S] : List S := by
  let := enumOrder S
  exact univ.sort (· ≤ ·)

theorem enum_nodup [Encodable S] : (enumAll S).Nodup := by
  let := enumOrder S
  exact sort_nodup _ _

theorem enum_mem [Encodable S] (x : S) : x ∈ enumAll S := by
  let := enumOrder S
  exact (mem_sort _).mpr (mem_univ _)

def splice [DecidableEq S] (p : S → V) (r : V → S) : List S → Equiv.Perm S
  | [] => Equiv.refl _
  | a :: w => (Equiv.swap a (r (p a))).trans (splice p r w)

omit [Fintype S] in
theorem join_cycles [DecidableEq S] (p : S → V) (r : V → S) (root : ∀ v, p (r v) = v) (w : List S) (nd : w.Nodup)
    (nonroot : ∀ x ∈ w, x ≠ r (p x)) :
    let e := splice p r w
    (∀ s, p (e s) = p s) ∧
      (∀ s, s ∉ w → s ≠ r (p s) → e s = s) ∧
      ∀ b : S → Bool, (∀ s, b (e s) = b s) → ∀ s ∈ w, b s = b (r (p s)) := by
  induction w with
  | nil => exact ⟨fun _ ↦ rfl,fun _ _ _ ↦ rfl,by simp⟩
  | cons s w ih =>
    obtain ⟨out,nodup⟩ := List.nodup_cons.mp nd
    let e := splice p r w
    obtain ⟨owner,idle,orbit⟩ := ih nodup (fun x hx ↦ nonroot x (List.mem_cons.mpr (.inr hx)))
    have hs := idle s out (nonroot s (List.mem_cons_self ..))
    let u := r (p s)
    let d := (Equiv.swap s u).trans e
    change (∀ s, p (d s) = p s) ∧ (∀ a, a ∉ s :: w → a ≠ r (p a) → d a = a) ∧
      ∀ b : S → Bool, (∀ s, b (d s) = b s) → ∀ x ∈ s :: w, b x = b (r (p x))
    refine ⟨?_,?_,?_⟩
    · intro x
      simp only [d,e,Equiv.trans_apply,owner,Equiv.swap_apply_def]
      split
      · subst x; exact root _
      · split
        · subst x; exact (root _).symm
        · rfl
    · intro x hx hx'
      have xs : x ≠ s := fun z ↦ hx (List.mem_cons.mpr (.inl z))
      have nw : x ∉ w := fun z ↦ hx (List.mem_cons.mpr (.inr z))
      by_cases q : x = u
      · subst x
        exact (hx' (by simp [u,root])).elim
      · simp [d,e,Equiv.swap_apply_of_ne_of_ne xs q,idle _ nw hx']
    · intro b fixed x hx
      have su : b s = b u := by simpa [d,e,hs] using fixed u
      have keep (y : S) : b (e y) = b y := by
        by_cases ys : y = s
        · subst y; rw [hs]
        by_cases yu : y = u
        · subst y
          exact (show b (e u) = b s by simpa [d,e] using fixed s).trans su
        simpa [d,e,Equiv.swap_apply_of_ne_of_ne ys yu] using fixed y
      rcases List.mem_cons.mp hx with h|h
      · subst x; exact su
      · exact orbit b keep x h

structure Cycle (p : S → V) (r : V → S) where
  step : Equiv.Perm S
  same (s : S) : p (step s) = p s
  const (b : S → Bool) (h : ∀ s, b s = true → b (step s) = true) (t : S) :
    b t = b (r (p t))

def cycles [Encodable S] [DecidableEq S] (p : S → V) (r : V → S)
    (root : ∀ v, p (r v) = v) : Cycle p r := by
  let w := (enumAll S).filter (fun s ↦ decide (s ≠ r (p s)))
  have co := join_cycles p r root w (enum_nodup.filter _) (fun x h ↦
    of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨splice p r w,co.1,?_⟩
  intro b h t
  by_cases st : t = r (p t)
  · exact congrArg b st
  · exact co.2.2 b (periodic _ b h) t (List.mem_filter.mpr ⟨enum_mem _,decide_eq_true st⟩)

variable {n m : ℕ} (A : SAT.CNF n m)
abbrev Port := Pos m ⊕ Edge A × Bool
abbrev Block := Pos m ⊕ Edge A
abbrev Ends := Block A × Bool

def owner : Port A → Pos m
  | .inl r => r
  | .inr (e,b) => if b then e.val.2 else e.val.1

abbrev Wiring := Cycle (owner A) Sum.inl

def wire : Wiring A := cycles (owner A) Sum.inl (fun _ ↦ rfl)

end MaxSim.Four
