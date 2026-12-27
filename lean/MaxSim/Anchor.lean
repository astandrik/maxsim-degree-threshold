import MaxSim.FiveReview
import MaxSim.Two

/-! In a near-winning world, each assigned group has either one row or
two same-sign rows on different tracks. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.SAT MaxSim.Cubic
variable {n m : ℕ} (A : CNF n m)

theorem lane_unique (p : C n m) (i k : R n m) (a : hit3 A i p) (b : hit3 A k p)
    (color : shade i = shade k) (tracks : lane i = lane k) : i = k := by
  obtain ⟨j,h⟩ := p
  by_cases e : h = 0
  · subst h
    rw [raw_link] at a b
    have z : shade (third A j) = true ∧ lane (third A j) = true := by
      unfold third
      cases original? A j <;> simp [shade,SAT.sign,lane,filler]
    have n₁ : shade (.inl (left j) : R n m) = false := rfl
    have p₁ : shade (.inl (right j) : R n m) = true := rfl
    have p₂ : lane (.inl (right j) : R n m) = false := by
      simp [right,pos,lane]
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      simp_all only [z.1,z.2,reduceCtorEq]
  · rw [← link3] at a b
    simp [Frame.link,gadget,e] at a b
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      simp_all [shade,lane,filler]

theorem crossed {i k : R n m} (s : shade i = shade k) (t : lane i ≠ lane k) :
    ⟪Q i,Q k⟫ = north n m^2 := by
  unfold Q pole
  rw [s]
  cases a : lane i <;> cases b : lane k <;> simp [a,b] at t <;>
    simp only [swap,Bool.false_eq_true,↓reduceIte,dot5] <;>
    linear_combination north n m ^ 2 * Frame.sg_sq (shade k)

def cost (n m : ℕ) := (2 - Real.sqrt (2+2*north n m^2))/4

theorem same_norm {i k : R n m} (s : shade i = shade k) (t : lane i ≠ lane k) :
    ‖Q i + Q k‖ = Real.sqrt (2+2*north n m^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (Q i + Q k))]
  congr 1
  rw [norm_add_sq_real,norm_q,norm_q,crossed s t]
  ring

variable {X : C n m → W} {f : R n m → C n m}
  (ok : (instance5 A).feasible X)
  (high : threshold n m - loss n m/4 ≤ (instance5 A).score X)
  (best : ∀ i, (instance5 A).row X i = ⟪Q i,X (f i)⟫)

include ok high best in
theorem onto_anchor : Function.Surjective (fun j : C n m ↦ f (anchor j)) := by
  have recov (j : C n m) : resolve (f (anchor j)) (shade (anchor j)) = j :=
    resolves A _ _ (near A ok high (anchor j) _ (best _)).1
  apply Finite.surjective_of_injective
  intro a b e
  change f (anchor a) = f (anchor b) at e
  have z := best (anchor a)
  rw [e] at z
  have c := monochrome A ok high _ _ _ z (best (anchor b))
  exact (recov a).symm.trans (by rw [e,c,recov])

include ok high best in
theorem fibre_cost (p : C n m) :
    (instance5 A).loss p (Model.fibre f p) =
      ((#(Model.fibre f p):ℝ)-1)*cost n m := by
  have least : 1 ≤ #(Model.fibre f p) := by
    obtain ⟨a,h⟩ := onto_anchor A ok high best p
    exact card_pos.mpr ⟨anchor a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have eq (i) (a : i ∈ Model.fibre f p) :
      (instance5 A).row X i = ⟪Q i,X p⟫ := by
    simpa only [(mem_filter.mp a).2] using best i
  have sign (i) (a : i ∈ Model.fibre f p) (k) (b : k ∈ Model.fibre f p) :
      shade i = shade k := monochrome A ok high i k p (eq i a) (eq k b)
  have inj : Set.InjOn lane (Model.fibre f p : Set (R n m)) := by
    intro i a k b h
    exact lane_unique A p i k (near A ok high i p (eq i a)).1
      (near A ok high k p (eq k b)).1 (sign i a k b) h
  have most : #(Model.fibre f p) ≤ 2 := by
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans_eq Fintype.card_bool
  by_cases small : #(Model.fibre f p) ≤ 1
  · rw [Model.loss_small _ _ small,le_antisymm small least]
    simp
  have card : #(Model.fibre f p) = 2 := by omega
  obtain ⟨i,k,ik,shape⟩ := card_eq_two.mp card
  have a : i ∈ Model.fibre f p := by rw [shape]; simp
  have b : k ∈ Model.fibre f p := by rw [shape]; simp
  have z := same_norm (sign i a k b) (fun h ↦ ik (inj a b h))
  rw [card,shape,Model.loss_pair _ _ ik]
  change 1/4*(‖Q i‖ + ‖Q k‖ - ‖Q i + Q k‖) = _
  rw [z,norm_q,norm_q,cost]
  push_cast
  ring

end MaxSim.Tracks
