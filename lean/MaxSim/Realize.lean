import MaxSim.Six
import MaxSim.Pivot
import MaxSim.Two

/-! Gap-preserving geometric realization, including every-column ID sensitivity. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Frame

variable {I J : Type} [Fintype I] (F : Frame I J)

/-- A sign choice for each column covers all rows. -/
def colourable : Prop := ∃ paint : J → Bool, ∀ i, ∃ j, F.link i j ∧ paint j = F.sign i

/-- There are as many designated rows as columns. A column can take at most one of
those rows if it is constrained to a single sign. -/
def anchors : Prop :=
  ∃ a : J → I, ∀ j p q, F.link (a p) j → F.link (a q) j → F.sign (a p) = F.sign (a q) → p = q

variable [Nonempty I] [Fintype J] [Nonempty J]

theorem high_cap (i : I) : F.model.rowHi i ≤ 1/4 + eps I^3/8 :=
  sup'_le _ _ fun j _ ↦ F.cap i j

theorem hi_total : F.model.totalHi < barrier I + 3*gap I/4 := by
  calc
    _ ≤ ∑ _i : I, (1/4 + eps I ^ 3/8) := sum_le_sum fun i _ ↦ F.high_cap i
    _ = (Fintype.card I : ℝ) * (1/4 + eps I^3/8) := by simp [mul_add]
    _ < _ := sum_cap

theorem edge_exact (all : ∀ i, ∃ j, F.link i j) (i : I) (j : J) :
    F.model.edge (barrier I) i j ↔ F.link i j := by
  have lb (u : I) : 1/4 ≤ F.model.rowHi u := by
    obtain ⟨p,hp⟩ := all u
    apply le_trans _ (F.model.le_high u p)
    rw [F.upper_eq]
    linarith [(F.inside hp).1]
  have total : (Fintype.card I : ℝ)/4 ≤ F.model.totalHi := by
    have h := sum_le_sum (s := univ) (fun t _ ↦ lb t)
    simpa [Model.totalHi,div_eq_mul_inv] using h
  have u := eps_small (I := I)
  have g := gap_bounds (I := I)
  unfold Model.edge
  rw [F.upper_eq]
  constructor
  · intro h
    by_contra hn
    linarith [F.outside hn,F.hi_total,lb i]
  · intro h
    have budget : eps I ^ 3 / 8 < gap I / 4 := by
      have c1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
      apply lt_of_le_of_lt _ (margin (I := I))
      exact le_mul_of_one_le_left (by have := u.1; positivity) c1
    unfold barrier
    linarith [F.high_cap i,(F.inside h).1]

/-- The same true assignment gives a strictly winning configuration. -/
theorem complete (h : F.colourable) :
    ∃ X, F.model.feasible X ∧ barrier I + gap I/4 < F.model.score X := by
  obtain ⟨b,hb⟩ := h
  let X := fun j ↦ F.model.c j + (1/4 : ℝ) • direction (b j)
  refine ⟨X,?_,?_⟩
  · intro j
    change ‖_ + _ - _‖ ≤ (1/4:ℝ)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,dir_norm]
    norm_num
  · have each (i : I) : 1/4 - 2*eps I^2 ≤ F.model.row X i := by
      obtain ⟨j,hj,eq⟩ := hb i
      apply le_trans _ (F.model.le_row X i j)
      dsimp only [X]
      rw [eq]
      exact F.dir_score hj
    have s := sum_le_sum (s := univ) fun i _ ↦ each i
    simp only [sum_const,card_univ,nsmul_eq_mul] at s
    unfold barrier Model.score
    linarith [gap_scale (I := I),(gap_bounds (I := I)).1]

/-- If the sum is even close, every single row has small deficit. -/
theorem each_high {X : J → V} (ok : F.model.feasible X)
    (near : barrier I - gap I/4 ≤ F.model.score X) (i : I) :
    1/4 + eps I^3/8 - gap I < F.model.row X i := by
  have d := single_le_sum (s := univ)
    (f := fun l ↦ 1/4 + eps I^3/8 - F.model.row X l)
    (fun l _ ↦ sub_nonneg.mpr ((F.model.row_le_hi ok l).trans (F.high_cap l))) (mem_univ i)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at d
  unfold Model.score at near
  linarith [sum_cap (I := I)]

theorem close_row {X : J → V} (ok : F.model.feasible X)
    (near : barrier I - gap I/4 ≤ F.model.score X) (i : I) (j : J)
    (eq : F.model.row X i = ⟪F.model.q i,X j⟫) :
    F.link i j ∧ 1/4 - gap I < ⟪F.model.q i,X j - F.model.c j⟫ := by
  have h := F.each_high ok near i
  rw [eq] at h
  have c := F.cap i j
  rw [F.upper_eq] at c
  constructor
  · by_contra hn
    have e := F.model.le_upper ok i j
    rw [F.upper_eq] at e
    linarith [F.outside hn,pow_pos (eps_small (I := I)).1 3]
  · rw [inner_sub_right]
    linarith

theorem compatible {X : J → V} (ok : F.model.feasible X)
    (near : barrier I - gap I/4 ≤ F.model.score X) (i k : I) (j : J)
    (ei : F.model.row X i = ⟪F.model.q i,X j⟫)
    (ek : F.model.row X k = ⟪F.model.q k,X j⟫) : F.sign i = F.sign k := by
  by_contra ne
  have c := (le_abs_self _).trans
    (abs_real_inner_le_norm (F.model.q i + F.model.q k) (X j - F.model.c j))
  rw [inner_add_left] at c
  have h := mul_le_mul (F.mixed ne).le (ok j) (norm_nonneg _) (by norm_num)
  change _ ≤ (17/10:ℝ)*(1/4) at h
  linarith [(F.close_row ok near i j ei).2,(F.close_row ok near k j ek).2,
    (gap_bounds (I := I)).2]

theorem sound {X : J → V} (ok : F.model.feasible X)
    (near : barrier I - gap I/4 ≤ F.model.score X) : F.colourable := by
  classical
  let b : J → Bool := fun j ↦ decide (∃ i, F.sign i = true ∧
    F.model.row X i = ⟪F.model.q i,X j⟫)
  refine ⟨b,?_⟩
  intro i
  obtain ⟨j,eq⟩ := F.model.row_winner X i
  refine ⟨j,(F.close_row ok near i j eq).1,?_⟩
  cases hs : F.sign i
  · apply decide_eq_false
    rintro ⟨k,t,ek⟩
    exact Bool.false_ne_true (hs.symm.trans ((F.compatible ok near i k j eq ek).trans t))
  · exact decide_eq_true ⟨i,hs,eq⟩

theorem win_iff :
    (∃ X, F.model.feasible X ∧ barrier I ≤ F.model.score X) ↔ F.colourable := by
  have h := (gap_bounds (I := I)).1
  constructor
  · rintro ⟨X,hx,t⟩
    exact F.sound hx (by linarith)
  · intro e
    obtain ⟨X,hx,t⟩ := F.complete e
    exact ⟨X,hx,by linarith⟩

/-- Every near winner has a distinct specialized row on each column.
Thus pinning any one column at its centre destroys even near feasibility. -/
theorem reset (anchor : F.anchors) {X : J → V} (ok : F.model.feasible X) (j : J)
    (atCentre : X j = F.model.c j) : F.model.score X < barrier I - gap I/4 := by
  by_contra! high
  obtain ⟨a,sep⟩ := anchor
  choose f hf using fun p ↦ F.model.row_winner X (a p)
  have hit (p : J) : F.link (a p) (f p) :=
    (F.close_row ok high (a p) (f p) (hf p)).1
  have inj : Function.Injective f := by
    intro p q h
    have eq := hf p
    rw [h] at eq
    exact sep (f q) p q (h ▸ hit p) (hit q) (F.compatible ok high _ _ _ eq (hf q))
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective inj j
  have gate := (F.close_row ok high (a p) (f p) (hf p)).2
  rw [hp,atCentre,sub_self,inner_zero_right] at gate
  linarith [(gap_bounds (I := I)).2]

/-- ID-only version of indispensability, witnessed by a single change across a gap. -/
def idPivot (j : J) : Prop :=
  ∃ X Y, F.model.feasible X ∧ F.model.feasible Y ∧ (∀ p, p ≠ j → X p = Y p) ∧
    barrier I + gap I/4 < F.model.score X ∧ F.model.score Y < barrier I - gap I/4

theorem id_iff (anchor : F.anchors) (j : J) : F.idPivot j ↔ F.colourable := by
  classical
  have pos := (gap_bounds (I := I)).1
  constructor
  · rintro ⟨X,_,hx,_,_,h,_⟩
    exact F.sound hx (by linarith)
  · intro sat
    obtain ⟨X,hx,h⟩ := F.complete sat
    let Y := Function.update X j (F.model.c j)
    have yj : Y j = F.model.c j := by simp [Y]
    have yp : ∀ p, p ≠ j → Y p = X p := fun p hp ↦ Function.update_of_ne hp _ _
    have hy : F.model.feasible Y := by
      intro p
      by_cases e : p = j
      · subst p
        rw [yj,sub_self,norm_zero]
        change (0:ℝ) ≤ 1/4
        norm_num
      · rw [yp p e]
        exact hx p
    exact ⟨X,Y,hx,hy,fun p hp ↦ (yp p hp).symm,h,F.reset anchor hy j yj⟩

theorem needed_iff (anchor : F.anchors) (j : J) :
    F.model.needed (fun z ↦ barrier I ≤ z) j ↔ F.colourable := by
  have g := (gap_bounds (I := I)).1
  constructor
  · rintro ⟨X,_,h,_,_,pass,_⟩
    exact F.win_iff.mp ⟨X,h,pass⟩
  · intro h
    obtain ⟨X,Y,hx,hy,same,pass,lose⟩ := (F.id_iff anchor j).mpr h
    exact ⟨X,Y,hx,hy,same,by linarith,by linarith⟩

end MaxSim.Frame
