import MaxSim.Curve

/-! Explicit six-coordinate realization. All coordinates use field operations only. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
namespace Frame
variable {I J : Type} [Fintype I] (F : Frame I J)
abbrev V := EuclideanSpace ℝ (Fin 6)

def vec (a b c d e f : ℝ) : V := WithLp.toLp 2 ![a,b,c,d,e,f]

theorem dot (a b c d e f g h i j k l : ℝ) :
    ⟪vec a b c d e f,vec g h i j k l⟫ =
      a*g + b*h + c*i + d*j + e*k + f*l := by
  simp [vec, PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def sg (x : Bool) : ℝ := if x then 1 else -1

theorem sg_sq (x : Bool) : sg x ^ 2 = 1 := by cases x <;> norm_num [sg]

def poly (z : ℝ) : ℝ := z^2+z^4+z^6+z^8

def bend (e z : ℝ) := e^2 * poly z

def gamma (h : ℝ) := (1-h)/(1+h)

def query (s : Bool) (e z : ℝ) : V :=
  let h := bend e z
  let g := gamma h
  let d := 2*e/(1+h)
  vec (g*(4/5)) (sg s*g*(3/5)) (d*z) (d*z^2) (d*z^3) (d*z^4)

def direction (s : Bool) : V := vec (4/5) (sg s*(3/5)) 0 0 0 0

theorem bend_nonneg (e z : ℝ) : 0 ≤ bend e z := by unfold bend poly; positivity

theorem bend_le (e : ℝ) {z : ℝ} (hz : 0 < z) (hle : z ≤ 1) :
    bend e z ≤ 4*e^2 := by
  unfold bend poly
  rw [mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
  linarith [pow_le_one₀ hz.le hle (n:=2),pow_le_one₀ hz.le hle (n:=4),
    pow_le_one₀ hz.le hle (n:=6),pow_le_one₀ hz.le hle (n:=8)]

theorem norm_one_of_sq (v : V) (h : ⟪v,v⟫ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

theorem query_norm (s : Bool) (e z : ℝ) : ‖query s e z‖ = 1 := by
  apply norm_one_of_sq
  have h := bend_nonneg e z
  have hn : 0 < 1+bend e z := by linarith
  simp only [query,gamma,dot]
  have sid : sg s = 1 ∨ sg s = -1 := by cases s <;> simp [sg]
  rcases sid with hs|hs <;> rw [hs] <;> field_simp <;> unfold bend poly <;> ring

theorem dir_norm (s : Bool) : ‖direction s‖ = 1 := by
  apply norm_one_of_sq
  unfold direction
  rw [dot]
  cases s <;> norm_num [sg]

theorem dot_dir (s : Bool) (e z : ℝ) :
    ⟪query s e z,direction s⟫ = gamma (bend e z) := by
  cases s <;> simp [query,direction,sg,dot] <;> ring

def b0 (x y w : ℝ) := x*y*w^2
def b1 (x y w : ℝ) := -((x+y)*w^2+2*w*x*y)
def b2 (x y w : ℝ) := x*y+2*w*(x+y)+w^2
def b3 (x y w : ℝ) := -(x+y+2*w)

def centre (e x y w : ℝ) : V :=
  vec (-1/64*(2*e*b0 x y w/(4/5))) 0 (-(b1 x y w)/64)
      (-(b2 x y w)/64) (-(b3 x y w)/64) (-1/64)

theorem quartic_expansion (z x y w : ℝ) :
    quartic z x y w = b0 x y w + b1 x y w*z + b2 x y w*z^2+b3 x y w*z^3+z^4 := by
  unfold quartic b0 b1 b2 b3
  ring

theorem centre_dot (s : Bool) (e z x y w : ℝ) :
    ⟪query s e z,centre e x y w⟫ =
      (2*e/64)/(1+bend e z)*(bend e z*b0 x y w - quartic z x y w) := by
  simp only [query,centre,gamma,dot,quartic_expansion]
  ring

theorem b0_bound {x y w : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) : 0 ≤ b0 x y w ∧ b0 x y w ≤ 1 := by
  have h : x*y ≤ 1 := by nlinarith
  unfold b0
  exact ⟨by positivity,by nlinarith [pow_le_one₀ hw hw' (n:=2)]⟩

/-- Norm control before adding a radius of 1/4. -/
theorem centre_norm {e x y w : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/16384)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) : ‖centre e x y w‖ ≤ 1/4 := by
  have b := b0_bound hx hx' hy hy' hw hw'
  have eb : e * b0 x y w ≤ 1 :=
    by nlinarith [b.1,b.2]
  have x1 : x * y ≤ 1 := by nlinarith
  have w2 := pow_le_one₀ hw hw' (n := 2)
  have b1' : -4 ≤ b1 x y w ∧ b1 x y w ≤ 0 := by
    unfold b1
    constructor
    · nlinarith [mul_le_mul (show x+y ≤ 2 by linarith) w2 (sq_nonneg w) (by norm_num),
        mul_le_mul hw' x1 (by positivity) (by norm_num)]
    · exact neg_nonpos.mpr (by positivity)
  have b2' : 0 ≤ b2 x y w ∧ b2 x y w ≤ 6 := by
    unfold b2
    constructor
    · positivity
    · nlinarith [mul_le_mul hw' (show x+y ≤ 2 by linarith) (by positivity) (by norm_num)]
  have b3' : -4 ≤ b3 x y w ∧ b3 x y w ≤ 0 := by unfold b3; constructor <;> linarith
  have v₀ : 0 ≤ e * b0 x y w := mul_nonneg he b.1
  have norm : ⟪centre e x y w,centre e x y w⟫ ≤ 1/16 := by
    unfold centre
    rw [dot]
    nlinarith only [mul_nonneg (sub_nonneg.mpr eb) v₀, v₀, eb,
      mul_nonneg (sub_nonneg.mpr b1'.1) (neg_nonneg.mpr b1'.2),
      mul_nonneg b2'.1 (sub_nonneg.mpr b2'.2), b1'.1,b2'.2,
      mul_nonneg (sub_nonneg.mpr b3'.1) (neg_nonneg.mpr b3'.2), b3'.1]
  rw [real_inner_self_eq_norm_sq] at norm
  nlinarith

def model : Model I J V where
  q i := query (F.sign i) (eps I) (F.node i)
  c j := centre (eps I) (F.node (F.a j)) (F.node (F.b j)) (F.node (F.c j))
  r _ := 1/4

theorem unit (i : I) : ‖F.model.q i‖ = 1 := query_norm _ _ _

variable [Nonempty I]

theorem small_centre (j : J) : ‖F.model.c j‖ ≤ 1/4 := by
  have a := F.node_bounds (F.a j)
  have b := F.node_bounds (F.b j)
  have c := F.node_bounds (F.c j)
  have h := eps_small (I := I)
  exact centre_norm h.1.le h.2 a.1.le a.2 b.1.le b.2 c.1.le c.2

omit [Nonempty I] in
theorem dot_formula (i : I) (j : J) :
    ⟪F.model.q i,F.model.c j⟫ =
      (2*eps I/64)/(1+bend (eps I) (F.node i))*
      (bend (eps I) (F.node i)*b0 (F.node (F.a j)) (F.node (F.b j))
        (F.node (F.c j)) - F.eval i j) := centre_dot _ _ _ _ _ _

theorem gamma_bounds (i : I) :
    1 - 8 * eps I ^ 2 ≤ gamma (bend (eps I) (F.node i)) ∧
    gamma (bend (eps I) (F.node i)) < 1 := by
  have z := F.node_bounds i
  have h := bend_nonneg (eps I) (F.node i)
  have he := (eps_small (I := I)).1
  have zp := z.1
  have v : 0 < bend (eps I) (F.node i) := by unfold bend poly; positivity
  have t := bend_le (eps I) z.1 z.2
  have den := show 0 < 1 + bend (eps I) (F.node i) by linarith
  rw [gamma, le_div_iff₀ den, div_lt_iff₀ den]
  constructor
  · nlinarith [mul_nonneg h (sq_nonneg (eps I))]
  · linarith

theorem close (i : I) : ‖F.model.q i - direction (F.sign i)‖ ≤ 4*eps I := by
  have a : ‖F.model.q i - direction (F.sign i)‖^2 ≤ 16*eps I^2 := by
    rw [norm_sub_sq_real,unit,dir_norm]
    have h : ⟪F.model.q i,direction (F.sign i)⟫ = gamma (bend (eps I) (F.node i)) :=
      dot_dir _ _ _
    linarith [(F.gamma_bounds i).1]
  nlinarith [(eps_small (I := I)).1, norm_nonneg (F.model.q i - direction (F.sign i))]

theorem mixed {i k : I} (diff : F.sign i ≠ F.sign k) :
    ‖F.model.q i + F.model.q k‖ < 17/10 := by
  have hd : ‖direction (F.sign i) + direction (F.sign k)‖^2 = (8/5:ℝ)^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right]
    unfold direction
    rw [dot,dot,dot,dot]
    cases hi : F.sign i <;> cases hk : F.sign k <;> norm_num [sg] <;> simp_all
  have e : F.model.q i + F.model.q k = (F.model.q i - direction (F.sign i)) +
      (F.model.q k - direction (F.sign k)) + (direction (F.sign i) + direction (F.sign k)) :=
    by abel
  rw [e]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have d := (norm_add_le _ _).trans (add_le_add (F.close i) (F.close k))
  nlinarith [(eps_small (I := I)).2]

theorem coeff {i : I} {j : J} :
    0 ≤ bend (eps I) (F.node i) *
      b0 (F.node (F.a j)) (F.node (F.b j)) (F.node (F.c j)) ∧
    bend (eps I) (F.node i) *
      b0 (F.node (F.a j)) (F.node (F.b j)) (F.node (F.c j)) ≤ 4 * eps I ^ 2 := by
  have a := F.node_bounds (F.a j)
  have b := F.node_bounds (F.b j)
  have c := F.node_bounds (F.c j)
  have t := b0_bound a.1.le a.2 b.1.le b.2 c.1.le c.2
  have z := F.node_bounds i
  have h := bend_nonneg (eps I) (F.node i)
  exact ⟨mul_nonneg h t.1, (mul_le_of_le_one_right h t.2).trans (bend_le _ z.1 z.2)⟩

theorem inside {i : I} {j : J} (h : F.link i j) :
    0 ≤ ⟪F.model.q i, F.model.c j⟫ ∧ ⟪F.model.q i, F.model.c j⟫ ≤ eps I^3/8 := by
  have he := (eps_small (I := I)).1
  have hn := bend_nonneg (eps I) (F.node i)
  have b := F.coeff (i := i) (j := j)
  rw [F.dot_formula,F.zero h, sub_zero]
  refine ⟨mul_nonneg (by positivity) b.1, ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1 + bend (eps I) (F.node i))]
  nlinarith only [mul_le_mul_of_nonneg_left b.2 he.le, mul_nonneg hn (pow_pos he 3).le]

theorem outside {i : I} {j : J} (h : ¬F.link i j) :
    ⟪F.model.q i, F.model.c j⟫ ≤ -gap I := by
  obtain ⟨he,hs⟩ := eps_small (I := I)
  have hn := bend_nonneg (eps I) (F.node i)
  have hz := F.node_bounds i
  have hc : bend (eps I) (F.node i) ≤ 1 :=
    (bend_le _ hz.1 hz.2).trans (by nlinarith)
  have b := F.coeff (i := i) (j := j)
  have d := eps_node (I := I)
  have p := F.off h
  have u := (gap_bounds (I := I)).1
  rw [dot_formula,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < 1 + bend (eps I) (F.node i))]
  have z := mul_le_mul_of_nonneg_left hc u.le
  unfold gap at z ⊢
  nlinarith only [z, mul_le_mul_of_nonneg_left p he.le,
    mul_le_mul_of_nonneg_left b.2 he.le, mul_le_mul_of_nonneg_left d he.le]

theorem margin : (Fintype.card I : ℝ) * (eps I ^ 3 / 8) < gap I / 4 := by
  have h := (eps_small (I := I)).2
  have hg := (gap_bounds (I := I)).1
  have z : (Fintype.card I : ℝ) * (eps I ^ 3 / 8) = (gap I / 128) * (eps I/8) := by
    rw [← gap_scale (I := I)]
    ring
  rw [z]
  nlinarith

omit [Nonempty I] in
theorem upper_eq (i : I) (j : J) :
    F.model.upper i j = ⟪F.model.q i, F.model.c j⟫ + 1/4 := by
  rw [Model.upper,unit]
  change _ + 1/4 * (1:ℝ) = _
  ring

theorem cap (i : I) (j : J) : F.model.upper i j ≤ 1/4 + eps I^3/8 := by
  rw [upper_eq]
  by_cases h : F.link i j
  · linarith [(F.inside h).2]
  · have he := (eps_small (I := I)).1
    linarith [F.outside h,(gap_bounds (I := I)).1,pow_pos he 3]

theorem sum_cap :
    (Fintype.card I : ℝ) * (1/4 + eps I^3/8) < barrier I + 3*gap I/4 := by
  unfold barrier
  linarith [margin (I := I)]

theorem dir_score {i : I} {j : J} (h : F.link i j) :
    1/4 - 2*eps I^2 ≤
      ⟪F.model.q i, F.model.c j + (1/4:ℝ) • direction (F.sign i)⟫ := by
  rw [inner_add_right,real_inner_smul_right]
  have hh : ⟪F.model.q i,direction (F.sign i)⟫ = gamma (bend (eps I) (F.node i)) :=
    dot_dir _ _ _
  linarith [(F.inside h).1,(F.gamma_bounds i).1]

end Frame
end MaxSim
