import MaxSim.Cubic

/-! Two ordered tracks for the *same* bounded-incidence formula.
An edge of a polygon on one track and a vertex on the other suffice. -/
open Finset
namespace MaxSim.Tracks
open MaxSim.SAT MaxSim.Cubic
variable {n m : ℕ} (A : CNF n m)

/-- Move the last negative link row of each cycle to the second track. -/
def lane : R n m → Bool
  | .inl (.inl (_,t,b)) => decide (t.val = m ∧ b = false)
  | .inl (.inr _) => true
  | .inr (_,k) => decide (k = 2)

def key : R n m → R n m
  | .inl (.inl (v,t,_)) => .inl (pos v t)
  | .inl (.inr i) => .inl (.inr i)
  | .inr (j,_) => .inl (.inl j)

def mark : R n m → ℕ
  | .inl (.inl _) => 1
  | _ => 0

def loc (i : R n m) : ℕ :=
  if lane i then 2 * number (key i) + mark i else number i

theorem mark_one (i : R n m) : mark i ≤ 1 := by
  rcases i with (j|k)|l <;> simp [mark]

theorem loc_lt (i : R n m) : loc i < 2*Fintype.card (R n m) := by
  have a := valid i
  have b := valid (key i)
  have c := mark_one i
  unfold loc
  split <;> omega

def back (a : ℕ) : R n m → R n m
  | .inl (.inl j) => if a = 1 then .inl (neg j.1 j.2.1) else filler j
  | i => i

theorem recover (i : R n m) (h : lane i = true) : back (mark i) (key i) = i := by
  rcases i with (⟨v,t,b⟩|k)|⟨j,k⟩
  · simp [lane] at h
    simp [h.2,back,mark,key,neg,pos]
  · rfl
  · simp [lane] at h
    simp [h,back,mark,key,filler]

theorem loc_inj {i k : R n m} (h : lane i = lane k) (e : loc i = loc k) : i = k := by
  unfold loc at e
  cases g : lane k
  · simp only [h,g,Bool.false_eq_true,↓reduceIte] at e
    exact Cubic.inj e
  · simp only [h,g,↓reduceIte] at e
    have a := mark_one i
    have b := mark_one k
    have u : key i = key k := Cubic.inj (by omega)
    have w : mark i = mark k := by omega
    exact (recover i (h.trans g)).symm.trans (by rw [u,w,recover k g])

/-- Position of the two adjacent occurrences and the single remaining occurrence. -/
def pair (p : C n m) : R n m × R n m × R n m :=
  let j := p.1
  if p.2 = 0 then
    if j.2.1.val = m then (filler j,.inl (left j),.inl (right j))
    else (.inl (left j),.inl (right j),third A j)
  else (.inr (j,0),.inr (j,1),filler j)

theorem pair_graph (i : R n m) (p : C n m) :
    let (a,b,c) := pair A p
    hit3 A i p ↔ i = a ∨ i = b ∨ i = c := by
  obtain ⟨j,k⟩ := p
  by_cases e : k = 0
  · subst k
    rw [raw_link]
    by_cases h : j.2.1.val = m
    · have hn : original? A j = none := by simp [original?,h]
      simp [pair,third,h,hn]
      tauto
    · simp [pair,h]
  · rw [← link3]
    simp [Frame.link,gadget,pair,e]

theorem pair_structure (p : C n m) :
    let (a,b,c) := pair A p
    lane a = lane b ∧ lane b ≠ lane c ∧
      (loc a + 1 = loc b ∨ loc b + 1 = loc a) := by
  obtain ⟨⟨v,t,b⟩,k⟩ := p
  by_cases e : k = 0
  · subst k
    by_cases h : t.val = m
    · cases b <;>
        simp [pair,loc,lane,key,number,mark,left,right,neg,pos,filler,h,next]
      omega
    · have h₀ : lane (third A (v,t,b)) = true := by
        unfold third
        cases original? A (v,t,b) <;> simp [lane,filler]
      have lt : t.val < m := by omega
      cases b <;> simp_all [pair,loc,lane,left,right,pos,neg,number,next]
      omega
  · simp [pair,loc,lane,filler,e,number]

end MaxSim.Tracks

namespace MaxSim.Tracks

open MaxSim.Cubic MaxSim.SAT

/- Rational parameterization of the unit circle and the normal of the chord
through a,b. Taking a=b gives a tangent with the same normalization. -/
noncomputable section
def X (z : ℝ) := (1-z^2)/(1+z^2)
def Y (z : ℝ) := (2*z)/(1+z^2)
def A1 (a b : ℝ) := (1-a*b)/(1+a*b)
def A2 (a b : ℝ) := (a+b)/(1+a*b)
def product (t a b : ℝ) := X t*A1 a b + Y t*A2 a b

theorem unit (t : ℝ) : X t ^ 2 + Y t ^ 2 = 1 := by
  unfold X Y
  have h : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem deficit (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - product t a b = 2*(t-a)*(t-b)/((1+t^2)*(1+a*b)) := by
  unfold product X Y A1 A2
  have h : 0 < 1+t^2 := by positivity
  have e : 0 < 1+a*b := by positivity
  field_simp
  ring

theorem chord_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (la : a ≤ 1) (lb : b ≤ 1) :
    A1 a b ^ 2 + A2 a b ^ 2 ≤ 4 := by
  have e : 0 < 1+a*b := by positivity
  have h : (1+a^2)*(1+b^2) ≤ 2*2 := by
    exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by norm_num)
  have u : 1 ≤ 1+a*b := by nlinarith
  unfold A1 A2
  field_simp
  nlinarith [one_le_pow₀ u (n:=2)]

variable {n m : ℕ}
def delta0 (n m : ℕ) := (2*(Fintype.card (R n m):ℝ))⁻¹
def z (i : R n m) : ℝ := (loc i + 1 : ℝ) * delta0 n m

theorem dist_pos (n m : ℕ) : 0 < delta0 n m := by unfold delta0; positivity

theorem in_grid (i : R n m) : 0 < z i ∧ z i ≤ 1 := by
  have h : (loc i : ℝ) + 1 ≤ 2 * (Fintype.card (R n m):ℝ) := by exact_mod_cast loc_lt i
  unfold z delta0
  rw [← div_eq_mul_inv]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem sep {i l : R n m} (lt : loc i < loc l) : z i + delta0 n m ≤ z l := by
  have h : (loc i : ℝ)+1 ≤ loc l := by exact_mod_cast lt
  unfold z
  nlinarith [dist_pos n m]

def neighbours (a b : R n m) : Prop :=
  loc a = loc b ∨ loc a + 1 = loc b ∨ loc b + 1 = loc a

theorem distance {a b i : R n m} (nb : neighbours a b)
    (ha : lane i = lane a) (hb : lane i = lane b)
    (ia : i ≠ a) (ib : i ≠ b) :
    delta0 n m ^ 2 ≤ (z i-z a)*(z i-z b) := by
  have na : loc i ≠ loc a := fun e ↦ ia (loc_inj ha e)
  have ne : loc i ≠ loc b := fun e ↦ ib (loc_inj hb e)
  have p := dist_pos n m
  unfold neighbours at nb
  by_cases h : loc i < loc a
  · have e := sep h
    have f := sep (show loc i < loc b by omega)
    calc
      _ = delta0 n m * delta0 n m := by ring
      _ ≤ (z a-z i)*(z b-z i) :=
        mul_le_mul (by linarith) (by linarith) p.le (by linarith)
      _ = _ := by ring
  · have e := sep (show loc a < loc i by omega)
    have f := sep (show loc b < loc i by omega)
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) p.le (by linarith)

theorem circle_on {a b i : R n m} (h : i = a ∨ i = b) :
    product (z i) (z a) (z b) = 1 := by
  have e := deficit (z i) (in_grid a).1 (in_grid b).1
  rcases h with rfl|rfl <;> simp at e <;> linarith

theorem circle_off {a b i : R n m} (nb : neighbours a b)
    (ha : lane i = lane a) (hb : lane i = lane b)
    (ia : i ≠ a) (ib : i ≠ b) :
    product (z i) (z a) (z b) ≤ 1 - delta0 n m ^ 2/2 := by
  have d := distance nb ha hb ia ib
  obtain ⟨a₁,a₂⟩ := in_grid a
  obtain ⟨b₁,b₂⟩ := in_grid b
  obtain ⟨i₁,i₂⟩ := in_grid i
  have e := deficit (z i) a₁ b₁
  have den : (1+z i ^ 2)*(1+z a*z b) ≤ 2*2 :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by norm_num)
  suffices delta0 n m ^ 2/2 ≤ 1-product (z i) (z a) (z b) by linarith
  rw [e,le_div_iff₀ (by positivity)]
  nlinarith only [d,mul_le_mul_of_nonneg_left den (sq_nonneg (delta0 n m))]

end
end MaxSim.Tracks
