import MaxSim.Hardness

/-! Computable integer encoder. This module deliberately has no noncomputable section. -/
open Finset
namespace MaxSim.Cubic
open SAT MaxSim.Frame
variable {n m : ℕ}

/-- The actual dimension-six integer packets. The denominator is never zero on outputs. -/
structure Packet where
  den : ℕ
  num : Fin 6 → ℤ

def Packet.correct (p : Packet) (x : V) (z : ℕ) : Prop :=
  0 < p.den ∧ p.den ≤ z ∧ (∀ i, |p.num i| ≤ (z : ℤ)) ∧ decoded x p.den p.num

def rows (n m : ℕ) := (n+1)*(8*(m+1)) + m

def queryPacket (i : R n m) : Packet :=
  let k := rows n m
  let t := number i + 1
  ⟨qDen k t, qNum k t (shade i)⟩

def roots (A : CNF n m) (p : C n m) : R n m × R n m × R n m :=
  let j := p.1
  if p.2 = 0 then
    if j.2.1.val = m ∧ j.2.2 = false then (filler j,.inl (right j),.inl (left j))
    else (.inl (left j),.inl (right j),third A j)
  else (.inr (j,0),.inr (j,1),filler j)

def centrePacket (A : CNF n m) (p : C n m) : Packet :=
  let u := roots A p
  let k := rows n m
  ⟨cDen k,cNum k (number u.1+1) (number u.2.1+1) (number u.2.2+1)⟩

def rivalPacket (n m : ℕ) : Packet :=
  let k := rows n m
  ⟨1024*k*mag k, ![5*(64*(k:ℤ)*(mag k:ℤ)-1),0,0,0,0,0]⟩

theorem roots_eq (A : CNF n m) (p : C n m) :
    roots A p = ((gadget A).a p,(gadget A).b p,(gadget A).c p) := by
  by_cases h : p.2 = 0
  · by_cases k : seam p.1
    · simp [roots,gadget,h,k,k.1,k.2]
    · have a : ¬ (p.1.2.1.val = m ∧ p.1.2.2 = false) := k
      simp [roots,gadget,h,k,a]
  · simp [roots,gadget,h]

theorem packet_of_le {x : V} {p : Packet} {z : ℕ} (a : 0 < p.den) (b : p.den ≤ z)
    (c : ‖x‖ ≤ 1) (d : decoded x p.den p.num) : p.correct x z :=
  ⟨a,b,decoded_size d c b,d⟩

theorem query_correct (A : CNF n m) (i : R n m) :
    (queryPacket i).correct ((gadget A).model.q i) (sizeBound (rows n m)) := by
  have e : rows n m = Fintype.card (R n m) := (card_r _ _).symm
  have d := qDen_bounds (t := number i+1) (Fintype.card_pos (α := R n m))
    ((gadget A).valid i)
  unfold queryPacket
  rw [e]
  exact packet_of_le d.1 d.2 ((gadget A).unit i).le ((gadget A).q_decode i)

theorem centre_correct (A : CNF n m) (j : C n m) :
    (centrePacket A j).correct ((gadget A).model.c j) (sizeBound (rows n m)) := by
  have e : rows n m = Fintype.card (R n m) := (card_r _ _).symm
  have d := cDen_bounds (Fintype.card_pos (α := R n m))
  unfold centrePacket
  rw [e,roots_eq]
  exact packet_of_le d.1 d.2 (((gadget A).small_centre j).trans (by norm_num))
    ((gadget A).c_decode j)

theorem rival_correct (n m : ℕ) :
    (rivalPacket n m).correct (opp (R n m)) (sizeBound (rows n m)) := by
  have e : rows n m = Fintype.card (R n m) := (card_r _ _).symm
  have pos := mag_pos (I := R n m)
  have d : 1024*Fintype.card (R n m)*mag (Fintype.card (R n m)) ≤
      sizeBound (Fintype.card (R n m)) := by
    have e := Nat.pow_le_pow_right (Fintype.card_pos (α := R n m)) (show 10 ≤ 18 by decide)
    unfold mag sizeBound
    calc
      _ = 16777216*(Fintype.card (R n m))^10 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide) e
  unfold rivalPacket
  rw [e]
  refine packet_of_le ?_ d opp_norm opp_decode
  dsimp
  positivity

end MaxSim.Cubic
