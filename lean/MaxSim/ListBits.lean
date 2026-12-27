import MaxSim.Slide

/-! The common height bound also covers both actual list elements. -/
open RealInnerProductSpace
namespace MaxSim.Four

def shifts (m a b c : ℕ) (s : Bool) : Packet :=
  let q := emitC m a b c
  let d : ℕ := 48*(width m^2+a*b)*(width m^2+c*c)
  let t : ℤ := if s then 3 else -3
  ⟨5*q.den, ![5*q.num 0+4*(d:ℤ),5*q.num 1+t*d,5*q.num 2,5*q.num 3]⟩

variable {m a b c : ℕ}
theorem list_bound (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    5*(emitC m a b c).den ≤ bound m := by
  have inc := Nat.pow_le_pow_right hm (by decide : 2 ≤ 8)
  have f : width m ^ 2 + a*b ≤ 1048577*m^8 := by
    calc
      _ ≤ width m^2 + m*m := by gcongr
      _ = 1048576*m^8+m^2 := by unfold width scale; ring
      _ ≤ _ := by omega
  have h : width m ^ 2 + c*c ≤ 1048577*m^8 := by
    calc
      _ ≤ width m^2 + m*m := by gcongr
      _ = 1048576*m^8+m^2 := by unfold width scale; ring
      _ ≤ _ := by omega
  change 5*(192*(width m^2+a*b)*(width m^2+c*c)) ≤ _
  calc
    _ ≤ 5*(192*(1048577*m^8)*(1048577*m^8)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ f) h)
    _ = 1055533175931840*m^16 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (le_refl _)

theorem listed {v : Space} (s : Bool) (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (h : Represents m (emitC m a b c) v) (small : ‖v‖ ≤ 1/4) :
    Represents m (shifts m a b c s) (v + (1/4:ℝ) • pole s) := by
  have u : ‖v+(1/4:ℝ) • pole s‖ ≤ 1 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,pole_length,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith
  refine verified (Nat.mul_pos (by decide : (0:ℕ) < 5) h.1) (list_bound hm ha hb hc) u ?_
  let d : ℕ := 48*(width m^2+a*b)*(width m^2+c*c)
  have den : ((emitC m a b c).den:ℝ) = 4*(d:ℝ) := by
    simp only [d,emitC,Nat.cast_mul,Nat.cast_ofNat]
    ring
  intro i
  have k := h.2.2.2 i
  rw [den] at k
  simp only [shifts,Nat.cast_mul,Nat.cast_ofNat,den]
  change (5:ℝ)*(4*d)*(v+(1/4:ℝ) • pole s) i =
    ((![5*(emitC m a b c).num 0 + 4*(d:ℤ),
      5*(emitC m a b c).num 1 + (if s then (3:ℤ) else -3)*d,
      5*(emitC m a b c).num 2,5*(emitC m a b c).num 3] i:ℤ):ℝ)
  cases s <;> fin_cases i <;>
    simp only [pole,vector,mk,Bool.false_eq_true,↓reduceIte,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul] at * <;>
    norm_num at k ⊢ <;> linarith only [k]

variable {n : ℕ} [NeZero m] (A : SAT.CNF n m) (w : Wiring A)
noncomputable section
local notation "M" => Fintype.card (Row A)

def inputList (j : Col A) (s : Bool) := shifts M
  (num A (.inl (duo A j).1) + 1) (num A (.inl (duo A j).2) + 1)
  (num A (.inr (single A w j)) + 1) s

theorem height_list (j : Col A) (s : Bool) :
    Represents M (inputList A w j s) (choice A w j s) :=
  listed s (size_pos A) (Nat.succ_le_of_lt (num_lt A _)) (Nat.succ_le_of_lt (num_lt A _))
    (Nat.succ_le_of_lt (num_lt A _)) (height_center A w j) (center_bound A w j)

end
end MaxSim.Four
