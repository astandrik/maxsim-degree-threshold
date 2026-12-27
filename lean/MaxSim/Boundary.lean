import MaxSim.Shape

/-! Sharpness on the smallest nontrivial family of translates. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Body
variable (K : Body E)

def pair (q v d : E) : Shape Bool Bool E where
  q b := if b then v else q
  dom b := if b then K.translate d else K

theorem pair_score (q v d : E) (X : Bool → E) :
    (K.pair q v d).score X =
    (K.pair q v d).row X false + (K.pair q v d).row X true := by
  simp [Shape.score,add_comm]

theorem common_face (q w x : E) (hx : x ∈ K.dom) (a : ⟪q,x⟫ = K.high q)
    (b : ⟪w,x⟫ = K.high w) :
    K.high (q+w) = K.high q + K.high w := by
  apply le_antisymm
  · unfold high
    rw [inner_add_left]
    exact add_le_add (K.bound q (K.top_mem _)) (K.bound w (K.top_mem _))
  · rw [← a,← b,← inner_add_left]
    exact K.bound _ hx

theorem corner {q w d : E} (h : K.high (q+w) = K.high q + K.high w)
    (qd : ⟪q,d⟫ = 0) (wd : ⟪w,d⟫ < 0) :
    let M := K.pair q (q+w) d
    let T := K.high q + K.high (q+w)
    M.prefixTest (T ≤ ·) false (M.upper false true) ∧ ¬M.needed (T ≤ ·) true := by
  let v := q+w
  let M := K.pair q v d
  let T := K.high q + K.high v
  have top1 : M.upper false true = K.high q := by simp [M,pair,Shape.upper,translate_high,qd]
  have top2 : M.upper true true < K.high v := by
    simp [M,pair,Shape.upper,translate_high,v,inner_add_left,qd,wd]
  have a (Y : Bool → E) (hy : M.feasible Y) : M.row Y false ≤ K.high q := by
    obtain ⟨p,hp⟩ := M.row_winner Y false
    rw [hp]
    apply le_trans (M.le_upper hy false p)
    cases p
    · exact le_rfl
    · exact top1.le
  have b (Y : Bool → E) (hy : M.feasible Y) :
      M.row Y true ≤ K.high v ∧ (K.high v ≤ M.row Y true → ⟪v,Y false⟫ = K.high v) := by
    obtain ⟨p,hp⟩ := M.row_winner Y true
    have e := hp.trans_le (M.le_upper hy true p)
    cases p
    · change _ ≤ K.high v at e
      exact ⟨e,fun h' ↦ hp.symm.trans (le_antisymm e h')⟩
    · exact ⟨e.trans top2.le,fun g ↦ False.elim (top2.not_ge (g.trans e))⟩
  have both {y : E} (hy : y ∈ K.dom) (eq : ⟪v,y⟫ = K.high v) :
      ⟪q,y⟫ = K.high q := by
    unfold v at eq
    rw [inner_add_left,h] at eq
    exact le_antisymm (K.bound _ hy) (by linarith [K.bound w hy])
  have gain (Y : Bool → E) (hy : M.feasible Y) (eq : ⟪v,Y false⟫ = K.high v) :
      T ≤ M.score Y := by
    have g := both (hy false) eq
    unfold M
    rw [pair_score]
    exact add_le_add (g.symm.trans_le (M.le_row Y false false))
      (eq.symm.trans_le (M.le_row Y true false))
  change M.prefixTest (T ≤ ·) false (M.upper false true) ∧ ¬M.needed (T ≤ ·) true
  constructor
  · let X : Bool → E := fun p ↦ if p then d + K.top v else K.top v
    have hx : M.feasible X := by
      intro p
      cases p
      · exact K.top_mem _
      · exact ⟨K.top v,K.top_mem v,rfl⟩
    refine ⟨X,hx,gain X hx rfl,?_⟩
    intro p hp
    cases p
    · exact (top1.not_lt hp).elim
    · exact (lt_irrefl _ hp).elim
  · rintro ⟨X,Y,hx,hy,same,win,lt⟩
    change K.high q + K.high v ≤ M.score X at win
    change M.score Y < M.score X at lt
    have sx : M.score X = M.row X false + M.row X true := K.pair_score q v d X
    have eq := (b X hx).2 (by linarith [a X hx])
    rw [same false (by decide)] at eq
    have gy := gain Y hy eq
    unfold T at gy
    linarith [a X hx,(b X hx).1]

/-- Universal correctness when a tie wins is equivalent to smoothness.
Two rows and one translated copy already test necessity. -/
theorem sharp :
    K.smooth ↔ ∀ q v d : E, q ≠ 0 → v ≠ 0 → ∀ T : ℝ,
      let M := K.pair q v d
      M.needed (T ≤ ·) true ↔ ∃ i, M.prefixTest (T ≤ ·) i (M.upper i true) := by
  constructor
  · intro h q v d hq hv T
    apply Shape.smooth_iff
    · exact fun _ _ e z ↦ le_trans z e
    · intro i
      cases i
      · exact hq
      · exact hv
    · intro j
      cases j
      · exact h
      · exact K.smooth_translate h d
  · intro universal x hx q w nq a b d qd
    have eq := K.common_face q w x hx a b
    have no (p : E) (hp : ⟪q,p⟫ = 0) (lt : ⟪w,p⟫ < 0) : False := by
      have nv : q+w ≠ 0 := by
        have h : ⟪q+w,p⟫ < 0 := by rw [inner_add_left,hp,zero_add];exact lt
        intro bad
        simp [bad] at h
      have c := K.corner eq hp lt
      exact c.2 ((universal q (q+w) p nq nv _).mpr ⟨false,c.1⟩)
    rcases lt_trichotomy ⟪w,d⟫ 0 with h|h|h
    · exact (no d qd h).elim
    · exact h
    · exact (no (-d) (by rw [inner_neg_right,qd,neg_zero])
        (by rw [inner_neg_right];linarith)).elim

/-- The normal condition is ordinary uniqueness of the supporting ray, not
uniqueness of a maximizer for each direction. -/
theorem normal_ray :
    K.smooth ↔ ∀ x ∈ K.dom, ∀ q v : E, q ≠ 0 → v ≠ 0 →
      ⟪q,x⟫ = K.high q → ⟪v,x⟫ = K.high v → ∃ t : ℝ, 0 < t ∧ v = t • q := by
  constructor
  · intro h x hx q v hq hv a b
    let t : ℝ := ⟪q,v⟫ / ⟪q,q⟫
    have pos : 0 < ⟪q,q⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hq) _
    let d := v - t • q
    have dp : ⟪q,d⟫ = 0 := by
      rw [show d = v - t • q from rfl,inner_sub_right,real_inner_smul_right]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ pos.ne').symm
    have dv := h x hx q v hq a b d dp
    have dd : ⟪d,d⟫ = 0 := by
      conv_lhs => lhs; unfold d
      rw [inner_sub_left,real_inner_smul_left,dp,dv]
      ring
    rw [real_inner_self_eq_norm_sq] at dd
    have eq : v = t • q := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp dd))
    obtain ⟨p,hp⟩ := K.full
    have qlt := (K.interior_strict hq hp).trans_eq a.symm
    have vlt := (K.interior_strict hv hp).trans_eq b.symm
    rw [eq,real_inner_smul_left,real_inner_smul_left] at vlt
    exact ⟨t,by nlinarith,eq⟩
  · intro r x hx q v hq a b d hd
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨t,_,e⟩ := r x hx q v hq hv a b
    rw [e,real_inner_smul_left,hd,mul_zero]

end Body
end MaxSim
