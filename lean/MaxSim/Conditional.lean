import MaxSim.Cap
import MaxSim.Two

/-! From every row's pivotality decision to a finite assignment problem with
attainability flags. No generic-position or gap hypothesis at the cuts. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim
open Caps
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype I] [Fintype J] [Nonempty J] [DecidableEq J]
namespace Model
variable (M : Model I J E)

def arm (s : Finset I) := ∑ i ∈ s, M.q i

def bid (i : I) (t : ℝ) (j : J) (s : Finset I) :=
  amount (M.q i) (M.c j) (M.r j) t (M.arm s)

def attained (i : I) (t : ℝ) (j : J) (s : Finset I) :=
  exactAt (M.q i) (M.c j) (M.r j) t (M.arm s)

def possibleAll (i : I) (t : ℝ) :=
  ∀ j, possible (M.q i) (M.c j) (M.r j) t

def capped (i : I) (t : ℝ) (j : J) :=
  allow (M.q i) (M.c j) (M.r j) t

def ceiling (i : I) (t : ℝ) (f : I → J) :=
  ∑ j, M.bid i t j (fibre f j)

def present (i : I) (t : ℝ) (f : I → J) :=
  ∀ j, M.attained i t j (fibre f j)

def pay (f : I → J) (X : J → E) := ∑ j, ⟪M.arm (fibre f j),X j⟫

/-- A finite-support sum has the sum of the suprema, approached from below, and
attains it exactly when all components do. -/
theorem cut_plan {i : I} {t : ℝ} (hq : M.q i ≠ 0) (hr : ∀ j, 0 < M.r j)
    (ok : M.possibleAll i t) (f : I → J) :
    (∀ X, (∀ j, M.capped i t j (X j)) → M.pay f X ≤ M.ceiling i t f) ∧
    (∀ a, a < M.ceiling i t f → ∃ X, (∀ j, M.capped i t j (X j)) ∧ a < M.pay f X) ∧
    ((∃ X, (∀ j, M.capped i t j (X j)) ∧ M.pay f X = M.ceiling i t f) ↔
      M.present i t f) := by
  have cert (j : J) : Describes (M.capped i t j) (M.arm (fibre f j))
      (M.bid i t j (fibre f j)) (M.attained i t j (fibre f j)) :=
    formula hq (hr j) (ok j) _
  refine ⟨fun X hx ↦ sum_le_sum fun j _ ↦ (cert j).1 _ (hx j),?_,?_⟩
  · intro a h
    have p : 0 < (Fintype.card J : ℝ) := by positivity
    let δ := (M.ceiling i t f - a) / Fintype.card J
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) p
    choose X hx gt using fun j ↦ (cert j).2.1 δ hδ
    have d : (Fintype.card J : ℝ)*δ = M.ceiling i t f - a := mul_div_cancel₀ _ p.ne'
    have s := sum_lt_sum_of_nonempty univ_nonempty (fun j _ ↦ gt j)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, d] at s
    unfold ceiling at s
    exact ⟨X,hx,by unfold pay;linarith⟩
  · constructor
    · rintro ⟨X,hx,eq⟩ j
      apply (cert j).2.2.mp
      have le (k : J) := (cert k).1 _ (hx k)
      refine ⟨X j,hx j,le_antisymm (le j) (le_of_not_gt fun gt ↦ ?_)⟩
      exact eq.not_lt (sum_lt_sum (fun k _ ↦ le k) ⟨j,mem_univ j,gt⟩)
    · intro all
      choose X hx eq using fun j ↦ (cert j).2.2.mpr (all j)
      exact ⟨X,hx,sum_congr rfl fun j _ ↦ eq j⟩

/-- A ceiling exactly at the threshold needs both a favourable tie and attainment. -/
theorem test_iff {i : I} {t T : ℝ} {pass : ℝ → Prop}
    (hq : M.q i ≠ 0) (hr : ∀ j, 0 < M.r j)
    (includeAbove : ∀ z, T < z → pass z) (bound : ∀ z, pass z → T ≤ z) :
    M.prefixTest pass i t ↔ M.possibleAll i t ∧
      ∃ f : I → J, (∀ l, M.edge T l (f l)) ∧
        (T < M.ceiling i t f ∨
         (T = M.ceiling i t f ∧ pass T ∧ M.present i t f)) := by
  have mono : Monotone pass := by
    intro a b h ha
    rcases h.eq_or_lt with e|lt
    · rwa [← e]
    · exact includeAbove b ((bound _ ha).trans_lt lt)
  constructor
  · rintro ⟨X,hx,h,cap⟩
    have ok (j : J) : M.capped i t j (X j) := ⟨hx j,cap j⟩
    have all : M.possibleAll i t :=
      fun j ↦ (can_iff hq (hr j)).mp ⟨_,ok j⟩
    choose f hf using M.row_winner X
    have e : M.pay f X = M.score X := by
      unfold pay arm score
      rw [group_sum]
      exact sum_congr rfl fun l _ ↦ (hf l).symm
    have cert := M.cut_plan hq hr all f
    refine ⟨all,f,fun l ↦ M.winner_edge hx (bound _ h) (hf l),?_⟩
    have s := bound _ h
    have le := cert.1 X ok
    rcases lt_or_ge T (M.ceiling i t f) with lt|ge
    · exact .inl lt
    · have et : T = M.score X := by linarith
      exact .inr ⟨by linarith,et.symm ▸ h,
        cert.2.2.mp ⟨X,ok,by linarith⟩⟩
  · rintro ⟨ok,f,_,h⟩
    have cert := M.cut_plan hq hr ok f
    have ex : ∃ X, (∀ j, M.capped i t j (X j)) ∧ pass (M.pay f X) := by
      rcases h with lt|⟨e,passT,att⟩
      · obtain ⟨X,hx,gt⟩ := cert.2.1 T lt
        exact ⟨X,hx,includeAbove _ gt⟩
      · obtain ⟨X,hx,p⟩ := cert.2.2.mpr att
        exact ⟨X,hx,by rw [p,← e];exact passT⟩
    obtain ⟨X,hx,good⟩ := ex
    have le : M.pay f X ≤ M.score X := by
      unfold pay arm
      rw [group_sum]
      exact sum_le_sum fun a _ ↦ M.le_row X a (f a)
    exact ⟨X,fun j ↦ (hx j).1,mono le good,fun j ↦ (hx j).2⟩

end Model
end MaxSim
