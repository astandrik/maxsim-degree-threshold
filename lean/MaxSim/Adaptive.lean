import MaxSim.Hardness

/-! Consequences for adaptive ID-only algorithms. Lemmas do not assume that a
decision tree is efficiently constructible. The original no-query branch is explicit. -/
open Finset
noncomputable section
namespace MaxSim.Cubic
open SAT MaxSim.Frame

inductive Strategy (J : Type) where
  | leaf (answer : Bool)
  | ask (j : J) (next : V → Strategy J)

namespace Strategy
variable {J : Type} [DecidableEq J]

def answer (X : J → V) : Strategy J → Bool
  | .leaf b => b
  | .ask j f => answer X (f (X j))

def looks (X : J → V) : Strategy J → Finset J
  | .leaf _ => ∅
  | .ask j f => insert j (looks X (f (X j)))

def steps (X : J → V) : Strategy J → ℕ
  | .leaf _ => 0
  | .ask j f => steps X (f (X j)) + 1

theorem transcript (X Y : J → V) (s : Strategy J)
    (same : ∀ j ∈ looks X s, X j = Y j) :
    answer X s = answer Y s := by
  induction s with
  | leaf b => rfl
  | ask j f ih =>
    rw [answer,answer]
    have e := same j (by simp [looks])
    rw [← e]
    exact ih _ fun i h ↦ same i (by simp [looks,h])

theorem distinct_le (X : J → V) (s : Strategy J) : #(looks X s) ≤ steps X s := by
  induction s with
  | leaf b => simp [looks,steps]
  | ask j f ih =>
    rw [looks,steps]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

def readList (xs : List J) (X : J → V) (out : (J → V) → Bool) : Strategy J :=
  match xs with
  | [] => .leaf (out X)
  | j::t => .ask j (fun v ↦ readList t (Function.update X j v) out)

theorem read_correct (xs : List J) (X Y : J → V) (out : (J → V) → Bool)
    (base : ∀ i, i ∉ xs → Y i = X i) : answer X (readList xs Y out) = out X := by
  induction xs generalizing Y with
  | nil =>
    rw [show Y = X from funext fun i ↦ base i (by simp)]
    rfl
  | cons j t ih =>
    rw [readList,answer]
    apply ih
    intro i hi
    by_cases e : i = j
    · simp [e]
    · rw [Function.update_of_ne e]
      exact base i (by simp [e,hi])

theorem read_steps (xs : List J) (X Y : J → V) (out : (J → V) → Bool) :
    steps X (readList xs Y out) = xs.length := by
  induction xs generalizing Y with
  | nil => rfl
  | cons j t ih => simp [readList,steps,ih]

end Strategy

open Strategy

variable {n m : ℕ} (A : CNF n m)

def wins (X : C n m → V) : Prop := (gadget A).target < (gadget A).model.score X

def alwaysCorrect (s : Strategy (C n m)) :=
  ∀ X, (gadget A).model.feasible X → (answer X s = true ↔ wins A X)

def within (b : ℕ) : Prop := ∃ s, alwaysCorrect A s ∧
  ∀ X, (gadget A).model.feasible X → steps X s ≤ b

def resetAt (X : C n m → V) (j : C n m) :=
  Function.update X j ((gadget A).model.c j)

theorem resetAt_valid {X : C n m → V} (hx : (gadget A).model.feasible X) (j : C n m) :
    (gadget A).model.feasible (resetAt A X j) ∧ ¬wins A (resetAt A X j) := by
  have ok : (gadget A).model.feasible (resetAt A X j) := by
    intro i
    by_cases e : i = j
    · subst i
      simp only [resetAt,Function.update_self,sub_self,norm_zero]
      change (0:ℝ) ≤ 1/4
      norm_num
    · rw [resetAt,Function.update_of_ne e]
      exact hx i
  refine ⟨ok,?_⟩
  have h := (gadget A).reset_actual (anchored A) ok j (by simp [resetAt])
  unfold wins
  linarith [(gap_bounds (I := R n m)).1]

theorem distinguishing {X : C n m → V} (j : C n m) (s : Strategy (C n m))
    (diff : answer X s ≠ answer (resetAt A X j) s) : j ∈ looks X s := by
  by_contra miss
  apply diff
  apply transcript
  intro i hi
  have e : i ≠ j := by rintro rfl; contradiction
  rw [resetAt,Function.update_of_ne e]

theorem every_winning_path {s : Strategy (C n m)} (ok : alwaysCorrect A s)
    {X : C n m → V} (hx : (gadget A).model.feasible X) (win : wins A X) :
    looks X s = univ := by
  apply eq_univ_of_forall
  intro j
  obtain ⟨feas,lose⟩ := resetAt_valid A hx j
  apply distinguishing A j
  exact fun e ↦ lose ((ok _ feas).mp (e ▸ (ok X hx).mpr win))

theorem depth (b : ℕ) :
    within A b ↔ (satisfiable A → Fintype.card (C n m) ≤ b) := by
  classical
  have g := (gap_bounds (I := R n m)).1
  constructor
  · rintro ⟨s,h,le⟩ sat
    obtain ⟨X,hx,gt⟩ := target_yes A sat
    have eq := every_winning_path A h hx (show wins A X by unfold wins; linarith)
    simpa [eq] using (distinct_le X s).trans (le X hx)
  · intro h
    by_cases sat : satisfiable A
    · let all := (univ : Finset (C n m)).toList
      let out := fun X ↦ decide (wins A X)
      refine ⟨readList all 0 out,?_,?_⟩
      · intro X _
        rw [read_correct all X 0 out (by simp [all])]
        simp [out]
      · intro X _
        rw [read_steps]
        simpa [all] using h sat
    · refine ⟨.leaf false,?_,by simp [steps]⟩
      intro X hx
      simp only [answer,Bool.false_eq_true,false_iff,wins]
      linarith [target_no A sat hx]

variable {Ω : Type} [Fintype Ω]

open scoped Classical in
def error (X : C n m → V) (s : Strategy (C n m)) : ℝ :=
  if (answer X s = true ↔ wins A X) then 0 else 1

def probed (X : C n m → V) (j : C n m) (s : Strategy (C n m)) : ℝ :=
  if j ∈ looks X s then 1 else 0

theorem charge_error {X : C n m → V} (hx : (gadget A).model.feasible X) (h : wins A X)
    (j : C n m) (s : Strategy (C n m)) :
    1 ≤ probed X j s + error A X s + error A (resetAt A X j) s := by
  classical
  have e := (resetAt_valid A hx j).2
  have diff := distinguishing A (X := X) j s
  by_cases same : answer X s = answer (resetAt A X j) s
  · unfold probed error
    split_ifs <;> norm_num
    simp_all
  · have y := diff same
    simp only [probed,y,↓reduceIte,error]
    split_ifs <;> norm_num

/-- Pointwise two-sided error at most δ, arbitrary finite distribution over trees.
On every winning input, the expected number of distinct probes is at least
(1-2δ) times the entire document length. -/
theorem randomized (w : Ω → ℝ) (nw : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1)
    (s : Ω → Strategy (C n m)) (δ : ℝ)
    (budget : ∀ X, (gadget A).model.feasible X → ∑ t, w t * error A X (s t) ≤ δ)
    {X : C n m → V} (hx : (gadget A).model.feasible X) (h : wins A X) :
    (1-2*δ) * Fintype.card (C n m) ≤ ∑ t, w t * (#(looks X (s t)) : ℝ) := by
  have each (j : C n m) : 1-2*δ ≤ ∑ t, w t * probed X j (s t) := by
    have z := sum_le_sum (s := univ) fun t _ ↦
      mul_le_mul_of_nonneg_left (charge_error A hx h j (s t)) (nw t)
    simp only [mul_one,mul_add,sum_add_distrib,total] at z
    linarith [budget X hx,budget _ (resetAt_valid A hx j).1]
  have q := sum_le_sum (s := univ) (fun j _ ↦ each j)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,sum_comm] at q
  simpa [probed,← Finset.mul_sum,← sum_filter,mul_comm] using q

/-- The expected-probe lower bound is tight. With probability δ guess each bit,
and with the remaining probability read everything. -/
theorem randomized_upper (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1/2) :
    ∃ (w : Fin 3 → ℝ) (s : Fin 3 → Strategy (C n m)), (∀ t, 0 ≤ w t) ∧
      (∑ t, w t = 1) ∧ (∀ X, ∑ t, w t * error A X (s t) = δ) ∧
      ∀ X, ∑ t, w t * (steps X (s t) : ℝ) = (1-2*δ) * Fintype.card (C n m) := by
  classical
  let xs := (univ : Finset (C n m)).toList
  let out := fun X ↦ decide (wins A X)
  let full := readList xs 0 out
  refine ⟨![δ,δ,1-2*δ],![.leaf false,.leaf true,full],?_,?_,?_,?_⟩
  · intro t; fin_cases t <;> simp <;> linarith
  · simp [Fin.sum_univ_succ]
    ring
  · intro X
    have e : answer X full = out X := read_correct _ _ _ _ (by simp [xs])
    by_cases h : wins A X <;> simp [Fin.sum_univ_succ,error,e,answer,h,out]
  · intro X
    simp [Fin.sum_univ_succ,full,read_steps,steps,xs]

end MaxSim.Cubic
