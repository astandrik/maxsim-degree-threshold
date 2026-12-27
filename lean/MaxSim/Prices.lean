import MaxSim.Reads
import MaxSim.Four
import MaxSim.Optimum

/-! Optimal adaptive cost on both geometric families.
Each public instance is fixed before the strategy is chosen. -/
open Finset
noncomputable section
namespace MaxSim.Reads
variable {I J E : Type} [DecidableEq J] [Fintype J] [Nonempty J] [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Accept (D : Model I J E) (T : ℝ) (X : J → E) := T ≤ D.score X
def Binary (choice : (J → Bool) → J → E) (X : J → E) := ∃ b, X = choice b

theorem price (D : Model I J E) (T : ℝ) (choices : (J → Bool) → J → E)
    (P : Prop) (rad : ∀ j, 0 ≤ D.r j)
    (locality : ∀ b d j, b j = d j → choices b j = choices d j)
    (inside : ∀ b, D.feasible (choices b))
    (yes : P → ∃ b, T ≤ D.score (choices b))
    (no : ¬P → ∀ X, D.feasible X → D.score X < T)
    (reset : ∀ X, D.feasible X → ∀ p, X p = D.c p → D.score X < T)
    (flip : ∀ b, T ≤ D.score (choices b) → ∀ p d,
      (∀ j, j ≠ p → b j = d j) → b p ≠ d p → D.score (choices d) < T)
    {δ B : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1/2) (nb : 0 ≤ B) :
    (Within (Accept D T) D.feasible δ B ↔ (P → (1-2*δ)*Fintype.card J ≤ B)) ∧
    (Within (Accept D T) (Binary choices) δ B ↔ (P → (1-2*δ)*Fintype.card J ≤ B)) := by
  classical
  have full : P ↔ ∃ X, D.feasible X ∧ Accept D T X := by
    constructor
    · intro h
      obtain ⟨b,u⟩ := yes h
      exact ⟨choices b,inside b,u⟩
    · rintro ⟨X,h,a⟩
      exact by_contra fun l ↦ (no l X h).not_ge a
  have lists : P ↔ ∃ X, Binary choices X ∧ Accept D T X := by
    constructor
    · intro h
      obtain ⟨b,u⟩ := yes h
      exact ⟨choices b,⟨b,rfl⟩,u⟩
    · rintro ⟨_,⟨b,rfl⟩,a⟩
      exact full.mpr ⟨_,inside b,a⟩
  constructor
  · apply cost_iff _ _ P full _ lo hi nb
    intro X ok _ p
    let Y := Function.update X p (D.c p)
    have same (j : J) (h : j ≠ p) : X j = Y j := by simp [Y,h]
    have fy : D.feasible Y := by
      intro j
      by_cases q : j = p
      · subst j; simp [Y,rad]
      · rw [← same j q]; exact ok j
    exact ⟨Y,fy,(reset Y fy p (by simp [Y])).not_ge,same⟩
  · apply cost_iff _ _ P lists _ lo hi nb
    rintro _ ⟨b,rfl⟩ h p
    let d := Function.update b p (!b p)
    have same (j : J) (u : j ≠ p) : b j = d j := by simp [d,u]
    exact ⟨choices d,⟨d,rfl⟩,(flip b h p d same (by simp [d])).not_ge,
      fun j u ↦ locality b d j (same j u)⟩

variable {n m : ℕ} (A : SAT.CNF n m) {δ B : ℝ}
open MaxSim.Cubic MaxSim.Tracks in
theorem five_price (lo : 0 ≤ δ) (hi : δ ≤ 1/2) (nb : 0 ≤ B) :
    let D := instance5 A
    let test := Accept D (threshold n m)
    let cond := SAT.satisfiable A → (1-2*δ)*Fintype.card (C n m) ≤ B
    (Within test D.feasible δ B ↔ cond) ∧
    (Within test (Binary (fun b ↦ world A b 1)) δ B ↔ cond) := by
  have g := (loss_bounds n m).1
  apply price (instance5 A) (threshold n m) (fun b ↦ world A b 1) (SAT.satisfiable A)
    (fun _ ↦ by change (0:ℝ) ≤ 1/4; norm_num) _ _ _ _ _ _ lo hi nb
  · intro b d j h; simp only [world,h]
  · exact fun b ↦ allowed A b (by norm_num) le_rfl
  · intro h
    obtain ⟨b,hb⟩ := (sat_iff A).mpr h
    exact ⟨b,(discrete A b).mpr hb⟩
  · exact fun h _ hx ↦ (Tracks.no A h hx).trans (by linarith)
  · exact fun _ hx p h ↦ (Tracks.reset A hx p h).trans (by linarith)
  · exact fun _ h p _ s d ↦ (perturb A h p s d).trans_lt (by linarith)

open MaxSim.Four in
theorem four_price [NeZero m] (lo : 0 ≤ δ) (hi : δ ≤ 1/2) (nb : 0 ≤ B) :
    let w := wire A
    let D := model A w
    let test := Accept D (cutoff A)
    let cond := SAT.satisfiable A → (1-2*δ)*Fintype.card (Col A) ≤ B
    (Within test D.feasible δ B ↔ cond) ∧
    (Within test (Binary (two A w)) δ B ↔ cond) := by
  have g := (g_range (size_pos A)).1
  apply price (model A (wire A)) (cutoff A) (two A (wire A)) (SAT.satisfiable A)
    (fun _ ↦ by change (0:ℝ) ≤ 1/4; norm_num) _ (two_ok A (wire A)) _ _ _ _ lo hi nb
  · intro b d j h; simp only [two,h]
  · intro h
    obtain ⟨b,hb⟩ := (existence A (wire A)).mpr h
    exact ⟨b,le_trans (le_add_of_nonneg_right (by positivity)) (Four.yes A _ hb).le⟩
  · exact fun h _ hx ↦ (Four.no A _ hx h).trans (by linarith)
  · exact fun _ hx p h ↦ (Four.reset A _ hx p h).trans (by linarith)
  · exact fun b h p d s u ↦ (flip_loses A _ p b d h s u).trans (by linarith)

end MaxSim.Reads
