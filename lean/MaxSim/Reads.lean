import MaxSim.Setup

/-! Pointwise identification in the exact real query model.
The two-world inequality is the standard sensitive-coordinate bound. -/
open Finset
noncomputable section
namespace MaxSim.Reads

inductive Strategy (J E : Type) where
  | leaf (answer : Bool)
  | ask (j : J) (next : E → Strategy J E)

namespace Strategy
variable {J E : Type} [DecidableEq J]

def answer (X : J → E) : Strategy J E → Bool
  | .leaf b => b
  | .ask j f => answer X (f (X j))

def looks (X : J → E) : Strategy J E → Finset J
  | .leaf _ => ∅
  | .ask j f => insert j (looks X (f (X j)))

def steps (X : J → E) : Strategy J E → ℕ
  | .leaf _ => 0
  | .ask j f => steps X (f (X j)) + 1

theorem transcript (X Y : J → E) (s : Strategy J E)
    (same : ∀ j ∈ looks X s, X j = Y j) :
    answer X s = answer Y s := by
  induction s with
  | leaf b => rfl
  | ask j f ih =>
    rw [answer,answer]
    have e := same j (by simp [looks])
    rw [← e]
    exact ih _ fun i h ↦ same i (by simp [looks,h])

theorem distinct_le (X : J → E) (s : Strategy J E) : #(looks X s) ≤ steps X s := by
  induction s with
  | leaf b => simp [looks,steps]
  | ask j f ih =>
    rw [looks,steps]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

def readList (xs : List J) (X : J → E) (out : (J → E) → Bool) : Strategy J E :=
  match xs with
  | [] => .leaf (out X)
  | j::t => .ask j (fun v ↦ readList t (Function.update X j v) out)

theorem read_correct (xs : List J) (X Y : J → E) (out : (J → E) → Bool)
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

theorem read_steps (xs : List J) (X Y : J → E) (out : (J → E) → Bool) :
    steps X (readList xs Y out) = xs.length := by
  induction xs generalizing Y with
  | nil => rfl
  | cons j t ih => simp [readList,steps,ih]

end Strategy

open Strategy
variable {J E : Type} [DecidableEq J] (win : (J → E) → Prop)

open scoped Classical in
def error (X : J → E) (s : Strategy J E) : ℝ :=
  if (answer X s = true ↔ win X) then 0 else 1

def probed (X : J → E) (j : J) (s : Strategy J E) : ℝ :=
  if j ∈ looks X s then 1 else 0

theorem charge {X Y : J → E} (w : win X) (l : ¬win Y)
    (j : J) (h : ∀ k, k ≠ j → X k = Y k) (s : Strategy J E) :
    1 ≤ probed X j s + error win X s + error win Y s := by
  classical
  by_cases r : j ∈ looks X s
  · simp only [probed,r,↓reduceIte,error]
    split_ifs <;> norm_num
  · have eq := transcript X Y s fun k hk ↦ h k (fun u ↦ r (u ▸ hk))
    simp only [probed,r,↓reduceIte,error]
    split_ifs <;> norm_num
    simp_all

def Sensitive (feas : (J → E) → Prop) (X : J → E) : Prop :=
  ∀ j, ∃ Y, feas Y ∧ ¬win Y ∧ ∀ k, k ≠ j → X k = Y k

variable [Fintype J] (feas : (J → E) → Prop)

def Within (δ B : ℝ) : Prop :=
  ∃ k : ℕ, ∃ (w : Fin k → ℝ) (s : Fin k → Strategy J E), (∀ t, 0 ≤ w t) ∧
    (∑ t, w t = 1) ∧ (∀ X, feas X → ∑ t, w t * error win X (s t) ≤ δ) ∧
    ∀ X, feas X → ∑ t, w t * (#(looks X (s t)) : ℝ) ≤ B

theorem lower {k : ℕ} (w : Fin k → ℝ) (nw : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1)
    (s : Fin k → Strategy J E) (δ : ℝ)
    (budget : ∀ X, feas X → ∑ t, w t * error win X (s t) ≤ δ)
    {X : J → E} (ok : feas X) (h : win X) (forced : Sensitive win feas X) :
    (1-2*δ) * Fintype.card J ≤ ∑ t, w t * (#(looks X (s t)) : ℝ) := by
  have each (j : J) : 1-2*δ ≤ ∑ t, w t * probed X j (s t) := by
    obtain ⟨Y,fy,lose,d⟩ := forced j
    have z := sum_le_sum (s := univ) fun t _ ↦
      mul_le_mul_of_nonneg_left (charge win h lose j d (s t)) (nw t)
    simp only [mul_one,mul_add,sum_add_distrib,total] at z
    linarith [budget X ok,budget Y fy]
  have q := sum_le_sum (s := univ) (fun j _ ↦ each j)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,sum_comm] at q
  simpa [probed,← Finset.mul_sum,← sum_filter,mul_comm] using q

theorem cost_iff [Nonempty E] (P : Prop)
    (law : P ↔ ∃ X, feas X ∧ win X)
    (important : ∀ X, feas X → win X → Sensitive win feas X)
    {δ B : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1/2) (nonneg : 0 ≤ B) :
    Within win feas δ B ↔ (P → (1-2*δ)*Fintype.card J ≤ B) := by
  classical
  constructor
  · rintro ⟨k,w,s,nw,total,budget,cost⟩ p
    obtain ⟨X,f,h⟩ := law.mp p
    exact (lower win feas w nw total s δ budget f h (important X f h)).trans (cost X f)
  · intro enough
    by_cases p : P
    · let xs := (univ : Finset J).toList
      let out := fun X ↦ decide (win X)
      let full := readList xs (fun _ ↦ Classical.arbitrary E) out
      refine ⟨3,![δ,δ,1-2*δ],![.leaf false,.leaf true,full],?_,?_,?_,?_⟩
      · intro t; fin_cases t <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]
        ring
      · intro X _
        have e : answer X full = out X := read_correct _ _ _ _ (by simp [xs])
        by_cases h : win X <;> simp [Fin.sum_univ_succ,error,e,answer,h,out]
      · intro X _
        have v : (#(looks X full) : ℝ) ≤ (Fintype.card J : ℝ) := by
          exact_mod_cast card_le_univ (looks X full)
        simpa [Fin.sum_univ_succ,looks] using
          (mul_le_mul_of_nonneg_left v (show 0 ≤ 1-2*δ by linarith)).trans (enough p)
    · refine ⟨1,fun _ ↦ 1,fun _ ↦ .leaf false,by simp,by simp,?_,?_⟩
      · intro X f
        have h : ¬win X := fun q ↦ p (law.mpr ⟨X,f,q⟩)
        simp [error,answer,h,lo]
      · simp [looks,nonneg]

end MaxSim.Reads
