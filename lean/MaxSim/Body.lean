import MaxSim.Pivot

/-! Smoothness is tested by uniqueness of the supporting normal line. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
structure Body (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  dom : Set E
  compact : IsCompact dom
  convex : Convex ℝ dom
  full : (interior dom).Nonempty

namespace Body
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Body E)
open scoped Pointwise

def translate (d : E) : Body E where
  dom := d +ᵥ K.dom
  compact := K.compact.image (continuous_const.add continuous_id)
  convex := K.convex.vadd d
  full := by
    obtain ⟨x,hx⟩ := K.full
    rw [interior_vadd]
    exact ⟨d + x,x,hx,rfl⟩

theorem translated (d y : E) :
    y ∈ (K.translate d).dom ↔ ∃ x ∈ K.dom, d+x = y := by rfl

theorem exists_top (v : E) : ∃ x ∈ K.dom, ∀ y ∈ K.dom, ⟪v,y⟫ ≤ ⟪v,x⟫ := by
  have c : Continuous (fun x : E ↦ ⟪v,x⟫) := continuous_const.inner continuous_id
  exact K.compact.exists_isMaxOn (K.full.mono interior_subset) c.continuousOn

def top (v : E) : E := (K.exists_top v).choose
def high (v : E) : ℝ := ⟪v,K.top v⟫

theorem top_mem (v : E) : K.top v ∈ K.dom := (K.exists_top v).choose_spec.1

theorem bound (v : E) {x : E} (h : x ∈ K.dom) : ⟪v,x⟫ ≤ K.high v :=
  (K.exists_top v).choose_spec.2 x h

theorem high_eq {x v : E} (h : x ∈ K.dom) (g : ∀ y ∈ K.dom, ⟪v,y⟫ ≤ ⟪v,x⟫) :
    K.high v = ⟪v,x⟫ := le_antisymm (g _ (K.top_mem v)) (K.bound v h)

theorem translate_high (d v : E) : (K.translate d).high v = ⟪v,d⟫ + K.high v := by
  rw [← show ⟪v,d + K.top v⟫ = ⟪v,d⟫ + K.high v from inner_add_right _ _ _]
  apply high_eq
  · exact ⟨_,K.top_mem _,rfl⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := (K.translated d y).mp h
    rw [inner_add_right,inner_add_right]
    exact add_le_add le_rfl (K.bound v hx)

theorem interior_above (q : E) {b : ℝ} (h : b < K.high q) :
    ∃ y ∈ interior K.dom, b < ⟪q,y⟫ := by
  obtain ⟨x,hx⟩ := K.full
  let z := K.top q
  have hz : b < ⟪q,z⟫ := h
  let D := |⟪q,z⟫ - ⟪q,x⟫| + 1
  have pos : 0 < D := by unfold D; positivity
  obtain ⟨a,ha,ha'⟩ := exists_between
    (lt_min (show (0:ℝ) < 1 by norm_num) (div_pos (sub_pos.mpr hz) pos))
  obtain ⟨a1,a2⟩ := lt_min_iff.mp ha'
  have le : ⟪q,z⟫-⟪q,x⟫ ≤ D := by unfold D; linarith [le_abs_self (⟪q,z⟫-⟪q,x⟫)]
  have sm : a*(⟪q,z⟫-⟪q,x⟫) < ⟪q,z⟫ - b :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left le ha.le) ((lt_div_iff₀ pos).mp a2)
  refine ⟨a • x + (1-a) • z, K.convex.openSegment_interior_self_subset_interior hx
    (K.top_mem q) ⟨a,1-a,ha,sub_pos.mpr a1,by ring,rfl⟩,?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith

theorem step {y : E} (hy : y ∈ interior K.dom) (p : E) :
    ∃ z ∈ K.dom, ∀ q : E, ⟪q,p⟫ ≤ ⟪q,y⟫ →
      ⟪q,y⟫ ≤ ⟪q,z⟫ ∧ (⟪q,p⟫ < ⟪q,y⟫ → ⟪q,y⟫ < ⟪q,z⟫) := by
  obtain ⟨r,pos,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hin : ‖y-y‖ < r/2 := by simp [pos]
  obtain ⟨z,hz,e⟩ := Model.shift hin p
  exact ⟨z,h (by rw [Metric.mem_ball,dist_eq_norm];linarith),e⟩

/-- Any two supporting normals at one point induce the same tangent hyperplane.
In this formulation the second vector can also be zero. -/
def smooth : Prop :=
  ∀ x ∈ K.dom, ∀ q v : E, q ≠ 0 → ⟪q,x⟫ = K.high q → ⟪v,x⟫ = K.high v →
    ∀ d : E, ⟪q,d⟫ = 0 → ⟪v,d⟫ = 0

theorem smooth_translate (h : K.smooth) (d : E) : (K.translate d).smooth := by
  intro x hx q v hq a b
  obtain ⟨z,hz,rfl⟩ := (K.translated d x).mp hx
  rw [inner_add_right,translate_high] at a b
  exact h z hz q v hq (by linarith) (by linarith)

theorem transfer (h : K.smooth) {q x w : E} (hq : q ≠ 0) (hx : x ∈ K.dom)
    (hw : ⟪q,w⟫ = K.high q) (v : E) :
    ⟪v,x⟫ ≤ ⟪v,w⟫ ∨ ∃ z ∈ K.dom, ⟪q,z⟫ < ⟪q,w⟫ ∧ ⟪v,x⟫ ≤ ⟪v,z⟫ := by
  rcases (K.bound q (K.top_mem v)).lt_or_eq with lt | eq
  · exact .inr ⟨_,K.top_mem v,lt.trans_eq hw.symm,K.bound v hx⟩
  · have e := h _ (K.top_mem v) q v hq eq rfl (w-K.top v) (by rw [inner_sub_right,hw,eq];ring)
    rw [inner_sub_right] at e
    exact .inl ((K.bound v hx).trans_eq (sub_eq_zero.mp e).symm)

end Body
end MaxSim
