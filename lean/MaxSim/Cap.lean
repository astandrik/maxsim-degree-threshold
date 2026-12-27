import MaxSim.Pivot

/-! Exact values and attainability flags for an open cut of a closed ball. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A support value and the information lost by taking closure. -/
def Describes (ok : E → Prop) (v : E) (u : ℝ) (attain : Prop) : Prop :=
  (∀ x, ok x → ⟪v,x⟫ ≤ u) ∧
  (∀ δ : ℝ, 0 < δ → ∃ x, ok x ∧ u - δ < ⟪v,x⟫) ∧
  ((∃ x, ok x ∧ ⟪v,x⟫ = u) ↔ attain)

theorem attained {ok : E → Prop} {v : E} {u : ℝ}
    (ub : ∀ x, ok x → ⟪v,x⟫ ≤ u) {x : E} (hx : ok x) (h : ⟪v,x⟫ = u) :
    Describes ok v u True := by
  exact ⟨ub,fun δ hδ ↦ ⟨x,hx,by linarith⟩,
    ⟨fun _ ↦ trivial,fun _ ↦ ⟨x,hx,h⟩⟩⟩

/-- Blend a closed-cap optimizer with an interior point. -/
theorem blend {e v z y : E} {r d : ℝ}
    (hy : ‖y‖ ≤ r) (iy : ⟪e,y⟫ < d) (hz : ‖z‖ ≤ r) (iz : ⟪e,z⟫ ≤ d)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ x, (‖x‖ ≤ r ∧ ⟪e,x⟫ < d) ∧ ⟪v,z⟫ - δ < ⟪v,x⟫ := by
  let D := |⟪v,z⟫ - ⟪v,y⟫| + 1
  have d0 : 0 < D := by unfold D; positivity
  obtain ⟨t,h₁,h₂⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1) (div_pos hd d0))
  obtain ⟨t1,t2⟩ := lt_min_iff.mp h₂
  have td := (lt_div_iff₀ d0).mp t2
  have le : t*(⟪v,z⟫ - ⟪v,y⟫) < δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show ⟪v,z⟫ - ⟪v,y⟫ ≤ D by unfold D; linarith [le_abs_self (⟪v,z⟫ - ⟪v,y⟫)]) h₁.le) td
  refine ⟨t • y + (1-t) • z,⟨?_,?_⟩,?_⟩
  · apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h₁,
      abs_of_pos (sub_pos.mpr t1)]
    nlinarith
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    nlinarith
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith

theorem ball_zero {r : ℝ} (hr : 0 ≤ r) (v : E) :
    Describes (fun x ↦ ‖x‖ ≤ r) v (r * ‖v‖) True := by
  apply attained (x := tip 0 r v)
  · intro x hx
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · simpa only [sub_zero] using tip_in (0:E) hr v
  · simpa using tip_eq (0:E) r v

def cut (e : E) (r d : ℝ) (x : E) : Prop := ‖x‖ ≤ r ∧ ⟪e,x⟫ < d

theorem nonempty_cut {e : E} {r d : ℝ} (u : ‖e‖ = 1) (hr : 0 < r) :
    (∃ x, cut e r d x) ↔ -r < d := by
  constructor
  · rintro ⟨x,hx,xe⟩
    have le := abs_real_inner_le_norm e x
    rw [u,one_mul] at le
    linarith [(abs_le.mp le).1]
  · intro h
    refine ⟨(-r) • e,?_,?_⟩
    · rw [norm_smul,u,Real.norm_eq_abs,abs_neg,abs_of_pos hr,mul_one]
    · simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq,u,one_pow,mul_one] using h

theorem full_eq {v x : E} {r : ℝ} (hv : v ≠ 0) (hx : ‖x‖ ≤ r)
    (eq : ⟪v,x⟫ = r*‖v‖) : x = (r/‖v‖) • v := by
  have v₀ := norm_pos_iff.mpr hv
  have e : ‖x‖ = r := by
    have := abs_real_inner_le_norm v x
    nlinarith [le_abs_self ⟪v,x⟫]
  have al := Model.aligned (q:=v) (v:=x) (by rw [eq,e,mul_comm])
  calc
    _ = (‖v‖)⁻¹ • (‖v‖ • x) := (inv_smul_smul₀ v₀.ne' x).symm
    _ = _ := by rw [al,e,smul_smul,div_eq_inv_mul]

def height (e v : E) (r : ℝ) := r / ‖v‖ * ⟪e,v⟫

def perp (e v : E) := v - ⟪e,v⟫ • e

def sidePay (e v : E) (r d : ℝ) := d*⟪e,v⟫ + Real.sqrt (r^2-d^2) * ‖perp e v‖

theorem orth {e : E} (u : ‖e‖ = 1) (v : E) : ⟪e,perp e v⟫ = 0 := by
  rw [perp,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u]
  ring

theorem pyth {e : E} (u : ‖e‖ = 1) (v : E) :
    ‖perp e v‖^2 = ‖v‖^2-⟪e,v⟫^2 := by
  rw [perp,norm_sub_sq_real,real_inner_smul_right,real_inner_comm,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,u]
  ring

/-- A cap-face candidate z and its nonnegative radial multiplier.
The perpendicular component may vanish. -/
theorem face {e : E} {r d : ℝ} (u : ‖e‖ = 1) (hd : -r < d) (lt : d < r) (v : E) :
    ∃ z : E, ∃ μ : ℝ, ‖z‖ ≤ r ∧ ⟪e,z⟫ = d ∧ ⟪v,z⟫ = sidePay e v r d ∧
      ∀ x : E, ‖x‖ ≤ r → ⟪v,x⟫ - μ * ⟪e,x⟫ ≤ ⟪v,z⟫ - μ * d := by
  let a := ⟪e,v⟫
  let w := perp e v
  let b := ‖w‖
  let s := Real.sqrt (r^2-d^2)
  have rs : 0 < r^2-d^2 := by nlinarith [mul_pos (sub_pos.mpr lt) (by linarith : 0<r+d)]
  have hs : 0 < s := Real.sqrt_pos.mpr rs
  have ss : s^2 = r^2-d^2 := Real.sq_sqrt rs.le
  have hr : 0 < r := by linarith
  have decomp : v = w + a • e := (sub_add_cancel _ _).symm
  have ez : ⟪e,w⟫ = 0 := orth u v
  have bz : 0 ≤ b := norm_nonneg _
  let z := d • e + (s / b) • w
  let μ := a - (b/s)*d
  have proj : ⟪e,z⟫ = d := by
    unfold z
    rw [inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,u,ez]
    ring
  have pay : ⟪v,z⟫ = sidePay e v r d := by
    change ⟪v,z⟫ = d*a + s*b
    conv_lhs => rw [decomp,inner_add_left,real_inner_smul_left,proj]
    unfold z
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm e w,
      ez,real_inner_self_eq_norm_sq]
    change d*0 + s/b*b^2 + a*d = _
    by_cases bn : b = 0
    · simp [bn,mul_comm]
    · rw [sq,← mul_assoc,div_mul_cancel₀ _ bn]
      ring
  have dir : v - μ • e = (b/s) • z := by
    change _ = (b/s) • (d • e + (s/b) • w)
    have back : ((b/s)*(s/b)) • w = w := by
      by_cases z' : w = 0
      · simp [z']
      · have bp : 0 < b := norm_pos_iff.mpr z'
        rw [div_mul_div_cancel₀ hs.ne',div_self bp.ne',one_smul]
    rw [smul_add,smul_smul,smul_smul,back]
    unfold μ
    rw [sub_smul,sub_sub_eq_add_sub]
    dsimp only [a,w,perp]
    abel
  have nz : ‖z‖^2 = d^2+(s/b)^2*b^2 := by
    unfold z
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ez,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,u]
    change _ + _ + _ * b ^ 2 = _
    ring
  have length : ‖z‖ ≤ r ∧ (b/s)*r = (b/s)*‖z‖ := by
    by_cases bn : b = 0
    · simp [bn] at nz ⊢
      nlinarith [norm_nonneg z]
    · rw [← mul_pow,div_mul_cancel₀ _ bn] at nz
      have e' : ‖z‖ = r := by nlinarith [norm_nonneg z]
      exact ⟨e'.le,by rw [e']⟩
  refine ⟨z,μ,length.1,proj,pay,?_⟩
  intro x hx
  have cap := (le_abs_self _).trans (abs_real_inner_le_norm (v-μ • e) x)
  have bound := cap.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have atz : ⟪v-μ • e,z⟫ = ‖v-μ • e‖*r := by
    rw [dir,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg bz hs.le)]
    nlinarith only [congrArg (fun t ↦ t*‖z‖) length.2]
  rw [← atz,inner_sub_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,proj] at bound
  exact bound

/-- Formula for the support of a nonempty open slice. When the unconstrained
optimizer is on the face the value stays the same, but the flag changes. -/
theorem slice {e : E} {r d : ℝ} (u : ‖e‖ = 1)
    (hd : -r < d) (lt : d < r) (v : E) :
    Describes (cut e r d) v
      (if height e v r ≤ d then r*‖v‖ else sidePay e v r d)
      (v = 0 ∨ height e v r < d) := by
  have hr : 0 < r := by linarith
  obtain ⟨y,hy,iy⟩ := (nonempty_cut u hr).mpr hd
  by_cases hv : v = 0
  · subst v
    have hh : (if height e 0 r ≤ d then r*‖(0:E)‖ else sidePay e 0 r d) = 0 := by
      simp [sidePay,perp]
    rw [hh,show (0 = (0:E) ∨ height e 0 r < d) = True by simp]
    exact attained (by simp) (show cut e r d y from ⟨hy,iy⟩) (by simp)
  have full := ball_zero hr.le v
  let b := (r/‖v‖) • v
  have bb : ‖b‖ ≤ r := by simpa [tip,b] using tip_in (0:E) hr.le v
  have be : ⟪e,b⟫ = height e v r := real_inner_smul_right _ _ _
  have bv : ⟪v,b⟫ = r*‖v‖ := by simpa [tip,b] using tip_eq (0:E) r v
  split
  next low =>
    refine ⟨fun x hx ↦ full.1 x hx.1,?_,?_⟩
    · rw [← bv]
      exact blend hy iy bb (be.trans_le low)
    · constructor
      · rintro ⟨x,hx,eq⟩
        have eq' : x = b := full_eq hv hx.1 eq
        exact .inr (by rw [← be,← eq']; exact hx.2)
      · rintro (z|h)
        · exact (hv z).elim
        · exact ⟨b,⟨bb,be.trans_lt h⟩,bv⟩
  next high =>
    obtain ⟨z,μ,hz,ez,vz,sup⟩ := face u hd lt v
    have diff : ⟪v,z⟫ < ⟪v,b⟫ := by
      rw [bv]
      refine lt_of_le_of_ne (full.1 z hz) fun eq ↦ ?_
      have e' : z = b := full_eq hv hz eq
      exact high (be.symm.trans_le (by rw [← e',ez]))
    have pos : 0 < μ := by
      by_contra! bad
      have h := mul_le_mul_of_nonpos_left (not_le.mp high).le bad
      rw [← be] at h
      linarith [sup b bb]
    have strict (x : E) (hx : cut e r d x) : ⟪v,x⟫ < sidePay e v r d := by
      linarith [sup x hx.1,mul_lt_mul_of_pos_left hx.2 pos]
    refine ⟨fun x hx ↦ (strict x hx).le,?_,?_⟩
    · rw [← vz]
      exact blend hy iy hz ez.le
    · exact iff_of_false
        (fun ⟨x,hx,eq⟩ ↦ (strict x hx).ne eq)
        (by simp [hv,not_lt_of_ge (not_le.mp high).le])

def normal (q : E) := (‖q‖)⁻¹ • q
def offset (q c : E) (t : ℝ) := (t-⟪q,c⟫)/‖q‖

theorem norm_normal {q : E} (hq : q ≠ 0) : ‖normal q‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

theorem coordinate {q : E} (hq : q ≠ 0) (c x : E) (t : ℝ) :
    ⟪normal q,x-c⟫ < offset q c t ↔ ⟪q,x⟫ < t := by
  rw [normal,offset,real_inner_smul_left,inner_sub_right,← div_eq_inv_mul,
    div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hq)]
  exact sub_lt_sub_iff_right _

/-- The test imposes only strict caps on columns whose individual maximum exceeds t. -/
def allow (q c : E) (r t : ℝ) (x : E) :=
  ‖x-c‖ ≤ r ∧ (t < ⟪q,c⟫+r*‖q‖ → ⟪q,x⟫ < t)

def possible (q c : E) (r t : ℝ) :=
  t < ⟪q,c⟫+r*‖q‖ → -r < offset q c t

theorem can_iff {q c : E} {r t : ℝ} (hq : q ≠ 0) (hr : 0 < r) :
    (∃ x, allow q c r t x) ↔ possible q c r t := by
  constructor
  · rintro ⟨x,h,good⟩ lt
    exact (nonempty_cut (norm_normal hq) hr).mp
      ⟨x-c,h,(coordinate hq c x t).mpr (good lt)⟩
  · intro h
    by_cases cap : t < ⟪q,c⟫+r*‖q‖
    · obtain ⟨z,hz,h'⟩ := (nonempty_cut (norm_normal hq) hr).mpr (h cap)
      refine ⟨z+c,by simpa,fun _ ↦ (coordinate hq c _ t).mp ?_⟩
      simpa only [add_sub_cancel_right] using h'
    · exact ⟨c,by simpa using hr.le,fun e ↦ False.elim (cap e)⟩

def amount (q c : E) (r t : ℝ) (v : E) : ℝ :=
  ⟪v,c⟫ + if t < ⟪q,c⟫+r*‖q‖ then
    if height (normal q) v r ≤ offset q c t then r*‖v‖
    else sidePay (normal q) v r (offset q c t)
  else r*‖v‖

def exactAt (q c : E) (r t : ℝ) (v : E) : Prop :=
  t < ⟪q,c⟫+r*‖q‖ → v = 0 ∨ height (normal q) v r < offset q c t

theorem translate {ok : E → Prop} {v : E} {u : ℝ} {att : Prop} (c : E)
    (h : Describes ok v u att) :
    Describes (fun x ↦ ok (x-c)) v (⟪v,c⟫ + u) att := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have t := h.1 (x-c) hx
    rw [inner_sub_right] at t
    linarith
  · intro δ pos
    obtain ⟨x,okx,hx⟩ := h.2.1 δ pos
    refine ⟨x+c,by simpa only [add_sub_cancel_right],?_⟩
    rw [inner_add_right]
    linarith
  · rw [← h.2.2]
    exact ⟨fun ⟨x,a,b⟩ ↦ ⟨x-c,a,by rw [inner_sub_right,b]; ring⟩,
      fun ⟨x,a,b⟩ ↦ ⟨x+c,by simpa only [add_sub_cancel_right],by rw [inner_add_right,b];ring⟩⟩

theorem formula {q c : E} {r t : ℝ} (hq : q ≠ 0) (hr : 0 < r)
    (can : possible q c r t) (v : E) :
    Describes (allow q c r t) v (amount q c r t v) (exactAt q c r t v) := by
  by_cases lt : t < ⟪q,c⟫+r*‖q‖
  · have h : offset q c t < r :=
      (div_lt_iff₀ (norm_pos_iff.mpr hq)).mpr (by linarith)
    have eq : allow q c r t = fun x ↦ cut (normal q) r (offset q c t) (x-c) := by
      funext x
      simp [allow,cut,lt,coordinate hq]
    rw [eq]
    simpa only [amount,lt,↓reduceIte,exactAt,true_implies] using
      translate c (slice (norm_normal hq) (can lt) h v)
  · have eq : allow q c r t = fun x ↦ ‖x-c‖ ≤ r := by funext x; simp [allow,lt]
    rw [eq]
    simpa [amount,exactAt,lt] using translate c (ball_zero hr.le v)

end MaxSim.Caps
