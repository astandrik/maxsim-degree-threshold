import MaxSim.Reduction
import MaxSim.Encoding

/-! Bounded degree on both sides. Each old column gets two dummy columns, two
complementary checks and a filler which absorbs the missing third occurrence.
The new clauses never constrain the old assignment. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Cubic
open MaxSim.SAT MaxSim.Frame
variable {n m : ℕ} (A : CNF n m)

abbrev C (n m : ℕ) := Col n m × Fin 3
abbrev R (n m : ℕ) := Row n m ⊕ C n m

def shade : R n m → Bool
  | .inl i => sign i
  | .inr (_,k) => decide (k ≠ 0)

def filler (j : Col n m) : R n m := .inr (j,2)

def hit3 (i : R n m) (p : C n m) : Prop :=
  match i with
  | .inl u => p.2 = 0 ∧ hit A u p.1
  | .inr (j,k) => j = p.1 ∧ (p.2 ≠ 0 ∨ (k = 2 ∧ original? A j = none))

def solves (colour : C n m → Bool) : Prop :=
  ∀ i, ∃ p, hit3 A i p ∧ colour p = shade i

theorem sat_iff : (∃ b, solves A b) ↔ satisfiable A := by
  constructor
  · rintro ⟨b,h⟩
    apply decode (A := A) (b := fun j ↦ b (j,0))
    intro i
    obtain ⟨⟨j,t⟩,⟨h₀,g⟩,w⟩ := h (.inl i)
    change t = 0 at h₀
    subst t
    exact ⟨j,g,w⟩
  · intro sat
    obtain ⟨b,hb⟩ := encode sat
    let c : C n m → Bool := fun p ↦ if p.2 = 0 then b p.1 else decide (p.2 = 2)
    refine ⟨c,?_⟩
    rintro (i|⟨j,k⟩)
    · obtain ⟨j,g,w⟩ := hb i
      exact ⟨(j,0),⟨rfl,g⟩,w⟩
    · by_cases e : k = 0
      · exact ⟨(j,1),⟨rfl,Or.inl (by simp)⟩,by simp [e,shade,c]⟩
      · exact ⟨(j,2),⟨rfl,Or.inl (by simp)⟩,by simp [e,shade,c]⟩

/-- The last dummy group for each variable immediately precedes the cyclic join. -/
def number : R n m → ℕ
  | .inl (.inl (v,t,b)) =>
    v.val * (8*(m+1)) + 6*(m+1) + 2*t.val + (if b then 0 else 1)
  | .inl (.inr k) => (n+1)*(8*(m+1))+k.val
  | .inr ((v,t,b),k) =>
    v.val * (8*(m+1)) + 3*(2*t.val+(if b then 0 else 1)) + k.val

theorem card_r (n m : ℕ) :
    Fintype.card (R n m) = (n+1)*(8*(m+1)) + m := by
  simp [R,C,Row,Col,Fintype.card_sum,Fintype.card_prod]
  ring

theorem card_c (n m : ℕ) :
    Fintype.card (C n m) = 6*(n+1)*(m+1) := by
  simp [C,Col,Fintype.card_prod]
  ring

theorem base_lt (v : Fin (n+1)) (m : ℕ) :
    v.val*(8*(m+1))+8*(m+1) ≤ (n+1)*(8*(m+1)) := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (8*(m+1)) v.isLt

theorem valid (i : R n m) : number i < Fintype.card (R n m) := by
  rw [card_r]
  rcases i with (⟨v,t,b⟩|k)|⟨⟨v,t,b⟩,k⟩
  · have := base_lt v m
    cases b <;> simp only [number,Bool.false_eq_true,↓reduceIte] <;> omega
  · simp [number]
  · have := base_lt v m
    cases b <;> simp only [number,Bool.false_eq_true,↓reduceIte] <;> omega

theorem base_inj (v w : Fin (n+1)) {s x y : ℕ} (hx : x < s) (hy : y < s)
    (eq : v.val*s+x = w.val*s+y) : v = w ∧ x = y := by
  rcases lt_trichotomy v.val w.val with h|h|h
  · have hl := Nat.mul_le_mul_right s h
    rw [Nat.succ_mul] at hl
    omega
  · rw [h] at eq
    exact ⟨Fin.ext h,by omega⟩
  · have hl := Nat.mul_le_mul_right s h
    rw [Nat.succ_mul] at hl
    omega

theorem inj : Function.Injective (number (n := n) (m := m)) := by
  have dis (v w : Fin (n+1)) (t u : Fin (m+1)) (b a : Bool) (k : Fin 3) :
      number (.inl (.inl (v,t,b))) ≠ number (.inr ((w,u,a),k)) := by
    intro h
    simp only [number,add_assoc] at h
    have e := (base_inj v w (by split_ifs <;> omega) (by split_ifs <;> omega) h).2
    split_ifs at e <;> omega
  have sm (v : Fin (n+1)) (t : Fin (m+1)) (b : Bool) (d : Fin m) :
      number (.inl (.inl (v,t,b))) < number (.inl (.inr d) : R n m) := by
    have := base_lt v m
    simp only [number]
    split <;> omega
  have sn (v : Fin (n+1)) (t : Fin (m+1)) (b : Bool) (k : Fin 3) (d : Fin m) :
      number (.inr ((v,t,b),k)) < number (.inl (.inr d) : R n m) := by
    have := base_lt v m
    simp only [number]
    split <;> omega
  rintro ((⟨v,t,b⟩|c)|⟨⟨v,t,b⟩,k⟩) ((⟨w,u,a⟩|d)|⟨⟨w,u,a⟩,l⟩) h
  · simp only [number,add_assoc] at h
    obtain ⟨rfl,e⟩ := base_inj v w (by split_ifs <;> omega) (by split_ifs <;> omega) h
    have tu : t = u := Fin.ext (by split_ifs at e <;> omega)
    subst u
    cases a <;> cases b <;> simp_all
  · exact ((sm v t b d).ne h).elim
  · exact (dis v w t u b a l h).elim
  · exact ((sm w u a c).ne h.symm).elim
  · simp [number] at h;rw [Fin.ext h]
  · exact ((sn w u a l c).ne h.symm).elim
  · exact (dis w v u t a b k h.symm).elim
  · exact ((sn v t b k d).ne h).elim
  · simp only [number,add_assoc] at h
    obtain ⟨rfl,e⟩ := base_inj v w (by split_ifs <;> omega) (by split_ifs <;> omega) h
    have tu : t = u := Fin.ext (by split_ifs at e <;> omega)
    have kl : k = l := Fin.ext (by split_ifs at e <;> omega)
    subst u; subst l
    cases a <;> cases b <;> simp_all

def seam (j : Col n m) : Prop := j.2.1.val = m ∧ j.2.2 = false

theorem seam_none {j : Col n m} (h : seam j) : original? A j = none := by
  simp [original?,h.1]

theorem line_pair {j : Col n m} (h : ¬seam j) :
    number (.inl (left j)) + 1 = number (.inl (right j)) ∨
    number (.inl (right j)) + 1 = number (.inl (left j)) := by
  obtain ⟨v,t,b⟩ := j
  cases b
  · have ht : t.val < m := by simp [seam] at h; omega
    left; simp [number,left,right,neg,pos,next,ht]; omega
  · right; simp [number,left,right,neg,pos]

theorem seam_pair {j : Col n m} (h : seam j) :
    number (filler j) + 1 = number (.inl (right j)) := by
  obtain ⟨v,t,b⟩ := j
  simp [seam] at h
  simp [number,filler,right,pos,h.1,h.2,next]
  omega

def third (j : Col n m) : R n m :=
  match original? A j with
  | none => filler j
  | some l => .inl (.inr l)

open scoped Classical in
def gadget : Frame (R n m) (C n m) where
  code := number
  valid := valid
  inj := inj
  sign := shade
  a p := if p.2 = 0 then
      if seam p.1 then filler p.1 else .inl (left p.1)
    else .inr (p.1,0)
  b p := if p.2 = 0 then .inl (right p.1) else .inr (p.1,1)
  c p := if p.2 = 0 then
      if seam p.1 then .inl (left p.1) else third A p.1
    else filler p.1
  adjacent p := by
    by_cases e : p.2 = 0
    · simp only [e,↓reduceIte]
      split
      next h => exact .inr (.inl (seam_pair h))
      next h => exact .inr (line_pair h)
    · simp [e,number]

theorem raw_link (i : R n m) (j : Col n m) :
    hit3 A i (j,0) ↔ i = .inl (left j) ∨ i = .inl (right j) ∨ i = third A j := by
  cases i with
  | inl t =>
    simp only [hit3,hit,third,← orig_iff]
    cases original? A j <;> simp [filler]
  | inr t =>
    obtain ⟨d,k⟩ := t
    by_cases e : d = j
    · subst d
      simp only [hit3,third]
      cases original? A j <;> simp [filler]
    · simp only [hit3,third]
      cases original? A j <;> simp [filler,e]

theorem link3 (i : R n m) (p : C n m) : (gadget A).link i p ↔ hit3 A i p := by
  classical
  obtain ⟨j,k⟩ := p
  by_cases e : k = 0
  · subst k
    rw [raw_link]
    by_cases hs : seam j
    · simp [Frame.link,gadget,hs,third,seam_none A hs]; tauto
    · simp [Frame.link,gadget,hs]
  · rcases i with i|⟨j',l⟩
    · simp [Frame.link,gadget,hit3,e,filler]
    · fin_cases l <;> simp [Frame.link,gadget,hit3,e,filler]

theorem has_link (i : R n m) : ∃ p, (gadget A).link i p := by
  rcases i with i|⟨j,k⟩
  · obtain ⟨j,hj⟩ := has_row A i
    exact ⟨(j,0), (link3 _ _ _).mpr ⟨rfl,hj⟩⟩
  · exact ⟨(j,1), (link3 _ _ _).mpr ⟨rfl,Or.inl (by simp)⟩⟩

theorem geometric (i : R n m) (j : C n m) :
    (gadget A).model.edge (barrier (R n m)) i j ↔ hit3 A i j :=
  ((gadget A).edge_exact (has_link A) i j).trans (link3 A i j)

theorem paint : (gadget A).colourable ↔ satisfiable A := by
  rw [← sat_iff]
  unfold colourable solves
  simp only [link3]
  rfl

def anchor (p : C n m) : R n m :=
  if p.2 = 0 then .inl (.inl p.1) else
    if p.2 = 1 then .inr (p.1,0) else .inr (p.1,1)

/-- Recover an anchor from a column and the sign of the row. -/
def resolve (p : C n m) (b : Bool) : C n m :=
  if p.2 = 0 then
    ((p.1.1,
      (if b ∧ p.1.2.2 = false then next p.1.2.1 else p.1.2.1),b),0)
  else (p.1, if b then 2 else 1)

theorem resolves (p a : C n m) (h : hit3 A (anchor a) p) :
    resolve p (shade (anchor a)) = a := by
  obtain ⟨j,b⟩ := a
  obtain ⟨t,k⟩ := p
  fin_cases b
  · simp [anchor,hit3] at h
    obtain ⟨rfl,(e|e|⟨_,e,_⟩)⟩ := h
    · simp [left,neg] at e
      subst j
      simp [resolve,anchor,SAT.sign,shade]
    · simp [right,pos] at e
      subst j
      cases t with
      | mk v z =>
        obtain ⟨u,b⟩ := z
        cases b <;> simp [resolve,anchor,SAT.sign,shade]
    · cases e
  · simp [anchor,hit3] at h
    simp [resolve,anchor,h.1,h.2,shade]
  · simp [anchor,hit3] at h
    simp [resolve,anchor,h.1,h.2,shade]

theorem anchored : (gadget A).anchors := by
  refine ⟨anchor,?_⟩
  intro p a b ha hb eq
  change shade _ = shade _ at eq
  rw [← resolves A p a ((link3 _ _ _).mp ha),eq]
  exact resolves A p b ((link3 _ _ _).mp hb)

theorem three (p : C n m) :
    #((gadget A).model.neighbours (barrier (R n m)) p) = 3 := by
  classical
  obtain ⟨j,k⟩ := p
  apply card_eq_three.mpr
  by_cases e : k = 0
  · subst k
    refine ⟨.inl (left j),.inl (right j),third A j,?_,?_,?_,?_⟩
    · simp [left,right,neg,pos]
    · unfold third; cases original? A j <;> simp [left,neg,filler]
    · unfold third; cases original? A j <;> simp [right,pos,filler]
    · ext i
      simp [Model.mem_neighbours,geometric,raw_link]
  · refine ⟨.inr (j,0),.inr (j,1),.inr (j,2),by simp,by simp,by simp,?_⟩
    ext i
    rcases i with i|⟨u,t⟩
    · simp [Model.mem_neighbours,geometric,hit3,e]
    · fin_cases t <;> simp [Model.mem_neighbours,geometric,hit3,e]

def columns (i : R n m) : Finset (C n m) := by
  classical
  exact univ.filter fun p ↦ hit3 A i p

theorem columns_iff (i : R n m) (p : C n m) :
    p ∈ columns A i ↔ hit3 A i p := by simp [columns]

theorem thin_rows (i : R n m) : #(columns A i) ≤ 3 := by
  classical
  rcases i with (⟨v,t,b⟩|l)|⟨j,k⟩
  · cases b
    · have sub : columns A (.inl (neg v t)) ⊆ {((v,t,true),0),((v,t,false),0)} := by
        rintro ⟨j,k⟩ hj
        obtain ⟨e,s⟩ := (columns_iff A _ _).mp hj
        change k = 0 at e
        rcases hit_neg s with rfl|rfl <;> simp [e]
      exact ((card_le_card sub).trans card_le_two).trans (by decide)
    · obtain ⟨u,rfl⟩ := prev t
      have sub : columns A (.inl (pos v (next u))) ⊆
          {((v,next u,true),0),((v,u,false),0)} := by
        rintro ⟨j,k⟩ hj
        obtain ⟨e,s⟩ := (columns_iff A _ _).mp hj
        change k = 0 at e
        rcases hit_pos s with rfl|rfl <;> simp [e]
      exact ((card_le_card sub).trans card_le_two).trans (by decide)
  · let literal := fun k ↦ (((A l k).1,l.castSucc,(A l k).2),(0 : Fin 3))
    have sub : columns A (.inl (.inr l)) ⊆ univ.image literal := by
      rintro ⟨⟨v,t,a⟩,k⟩ hj
      obtain ⟨e,s⟩ := (columns_iff A _ _).mp hj
      obtain ⟨eq,q,w⟩ := hit_orig s
      change k = 0 at e
      change t = l.castSucc at eq
      refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      simp [literal,e,eq,w]
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · have sub : columns A (.inr (j,k)) ⊆ univ.image (fun x : Fin 3 ↦ (j,x)) := by
      rintro ⟨p,t⟩ hj
      obtain ⟨e,_⟩ := (columns_iff A _ _).mp hj
      change j = p at e
      simp [e]
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem cubic_decision :
    (∃ X, (gadget A).model.feasible X ∧ barrier (R n m) ≤ (gadget A).model.score X) ↔
      satisfiable A := (gadget A).win_iff.trans (paint A)

theorem cubic_kills (p : C n m) {X : C n m → V}
    (ok : (gadget A).model.feasible X) (z : X p = (gadget A).model.c p) :
    (gadget A).model.score X < barrier (R n m) - gap (R n m)/4 :=
  (gadget A).reset (anchored A) ok p z

theorem pivotal (p : C n m) : (gadget A).idPivot p ↔ satisfiable A :=
  ((gadget A).id_iff (anchored A) p).trans (paint A)

end MaxSim.Cubic
