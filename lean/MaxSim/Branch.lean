import MaxSim.Conditional

/-! The excess-degree parameter. Labelled edges represent singletons or pairs.
For arbitrary local tables even negative second marginal costs are permitted. -/
open Finset
noncomputable section
namespace MaxSim.Branch
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def excess (G : J → Finset I) : ℕ := ∑ j, (#(G j) - 2)

/-- Keep two neighbours per column, enumerating which excess incidences are used. -/
def small (G H : J → Finset I) : Prop :=
  (∀ j, H j ⊆ G j) ∧ (∀ j, #(G j \ H j) ≤ 2)

def trials (H : J → Finset I) := (univ.sigma H).powerset

omit [Fintype I] [DecidableEq J] in
theorem number (G : J → Finset I) :
    ∃ H, small G H ∧ #(trials H) = 2 ^ excess G := by
  choose H sub size using fun j ↦ exists_subset_card_eq (Nat.sub_le #(G j) 2)
  refine ⟨H,⟨sub,fun j ↦ ?_⟩,?_⟩
  · rw [card_sdiff_of_subset (sub j),size]
    omega
  · simp [trials,excess,card_sigma,size]

abbrev Mark (I J : Type) := Finset (Σ _ : J, I)

def fixed (A : Mark I J) (j : J) : Finset I :=
  univ.filter fun i ↦ (⟨j,i⟩ : Σ _ : J, I) ∈ A

def fill (A : Mark I J) (P : J → Finset (Finset I)) (j : J) : Finset I :=
  fixed A j ∪ (P j).biUnion id

/-- Nonempty S of size one uses the row and the auxiliary vertex of its column.
A pair uses both row vertices. Conditions 3 and 4 prohibit vertex collisions.
The last condition covers every row exactly once including fixed rows. -/
def matching (G H : J → Finset I) (A : Mark I J) (P : J → Finset (Finset I)) : Prop :=
  A ∈ trials H ∧
  (∀ j, ∀ s ∈ P j, s.Nonempty ∧ s ⊆ G j \ H j) ∧
  (∀ j, ∀ s ∈ P j, ∀ t ∈ P j, s ≠ t → Disjoint s t) ∧
  (∀ j, ∀ s ∈ P j, ∀ t ∈ P j, #s = 1 → #t = 1 → s = t) ∧
  ∀ i, ∃! j, i ∈ fill A P j

variable {G H : J → Finset I} {A : Mark I J} {P : J → Finset (Finset I)}

theorem at_most_one (sm : small G H) (mat : matching G H A P) (j : J) :
    #(P j) ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  by_contra ne
  obtain ⟨ps,ss⟩ := mat.2.1 j s hs
  obtain ⟨pt,st⟩ := mat.2.1 j t ht
  have dis := mat.2.2.1 j s hs t ht ne
  have bound := (card_le_card (union_subset ss st)).trans (sm.2 j)
  rw [card_union_of_disjoint dis] at bound
  have h₁ := card_pos.mpr ps
  have h₂ := card_pos.mpr pt
  exact ne (mat.2.2.2.1 j s hs t ht (by omega) (by omega))

theorem reconstruct (sm : small G H) (mat : matching G H A P) :
    ∃ f : I → J, (∀ i, i ∈ G (f i)) ∧ ∀ j, Model.fibre f j = fill A P j := by
  have ok (j : J) : fill A P j ⊆ G j := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · have am := (mem_powerset.mp mat.1) ((mem_filter.mp h).2)
      exact (sm.1 j) ((mem_sigma.mp am).2)
    · obtain ⟨s,hs,e⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp ((mat.2.1 j s hs).2 e)).1
  choose f aux using fun i ↦ (mat.2.2.2.2 i).exists
  refine ⟨f,fun i ↦ ok (f i) (aux i),?_⟩
  intro j
  ext i
  simp only [Model.fibre,mem_filter,mem_univ,true_and]
  exact ⟨fun e ↦ e ▸ aux i,fun e ↦ (mat.2.2.2.2 i).unique (aux i) e⟩

def mark (H : J → Finset I) (f : I → J) : Mark I J :=
  univ.sigma fun j ↦ Model.fibre f j ∩ H j

def edges (H : J → Finset I) (f : I → J) (j : J) : Finset (Finset I) :=
  if Model.fibre f j \ H j = ∅ then ∅ else {Model.fibre f j \ H j}

omit [Fintype J] in
theorem entry {f : I → J} {j : J} {s : Finset I} (h : s ∈ edges H f j) :
    s.Nonempty ∧ s = Model.fibre f j \ H j := by
  unfold edges at h
  split at h
  · simp at h
  next ne =>
    have eq := mem_singleton.mp h
    exact ⟨eq.symm ▸ ne_empty_iff_nonempty.mp ne,eq⟩

theorem fill_eq (H : J → Finset I) (f : I → J) (j : J) :
    fill (mark H f) (edges H f) j = Model.fibre f j := by
  have eq : fixed (mark H f) j = Model.fibre f j ∩ H j := by
    ext i
    simp [fixed,mark]
  unfold fill
  rw [eq]
  have q : (edges H f j).biUnion id = Model.fibre f j \ H j := by
    unfold edges
    split
    next h => rw [h]; simp
    next => simp
  rw [q,union_comm,sdiff_union_inter]

theorem encode {f : I → J} (active : ∀ i, i ∈ G (f i)) (H : J → Finset I) :
    matching G H (mark H f) (edges H f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply mem_powerset.mpr
    rintro ⟨j,i⟩ hi
    exact mem_sigma.mpr ⟨mem_univ _,(mem_inter.mp (mem_sigma.mp hi).2).2⟩
  · intro j s h
    obtain ⟨hn,rfl⟩ := entry h
    refine ⟨hn,?_⟩
    intro i hi
    obtain ⟨m,t⟩ := mem_sdiff.mp hi
    rw [← (mem_filter.mp m).2] at t ⊢
    exact mem_sdiff.mpr ⟨active i,t⟩
  · intro j s h t e ne
    exact (ne ((entry h).2.trans (entry e).2.symm)).elim
  · intro j s h t e _ _
    exact (entry h).2.trans (entry e).2.symm
  · intro i
    simp only [fill_eq,Model.fibre,mem_filter,mem_univ,true_and]
    exact ⟨f i,rfl,fun _ h ↦ h.symm⟩

variable {W : Type} [AddCommGroup W]

/-- Baseline terms are mandatory, even on a branch with no residual edges. -/
def weight (v : J → Finset I → W) (A : Mark I J) (P : J → Finset (Finset I)) :=
  ∑ j, (v j (fixed A j) +
    ∑ s ∈ P j, (v j (fixed A j ∪ s) - v j (fixed A j)))

theorem recover_weight (v : J → Finset I → W) (sm : small G H)
    (mat : matching G H A P) :
    weight v A P = ∑ j, v j (fill A P j) := by
  refine sum_congr rfl fun j _ ↦ ?_
  have h := at_most_one sm mat j
  by_cases e : P j = ∅
  · simp [e,fill]
  have m := card_pos.mpr (ne_empty_iff_nonempty.mp e)
  obtain ⟨s,hp⟩ := card_eq_one.mp (show #(P j) = 1 by omega)
  simp [fill,hp]

/-- A generic local objective, including vectors of weights. -/
theorem assignment_iff (v : J → Finset I → W) (good : W → Prop) (sm : small G H) :
    (∃ f : I → J, (∀ i, i ∈ G (f i)) ∧ good (∑ j, v j (Model.fibre f j))) ↔
    ∃ A P, matching G H A P ∧ good (weight v A P) := by
  constructor
  · rintro ⟨f,act,pass⟩
    have e := encode act H
    refine ⟨_,_,e,?_⟩
    rwa [recover_weight v sm e,show (∑ j, v j (fill (mark H f) (edges H f) j)) =
      ∑ j, v j (Model.fibre f j) from sum_congr rfl fun j _ ↦ congrArg (v j) (fill_eq _ _ j)]
  · rintro ⟨A,P,h,ok⟩
    obtain ⟨f,hf,e⟩ := reconstruct sm h
    refine ⟨f,hf,?_⟩
    rw [recover_weight v sm h] at ok
    simpa only [e] using ok

end MaxSim.Branch

namespace MaxSim.Model
open Branch
variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] [DecidableEq J]
variable (M : Model I J E)

open scoped Classical in
def weightedBid (i : I) (t : ℝ) (j : J) (s : Finset I) : ℝ × ℤ :=
  (M.bid i t j s, if M.attained i t j s then 0 else -1)

def adequate (pass : ℝ → Prop) (T : ℝ) (z : ℝ × ℤ) :=
  T < z.1 ∨ (T = z.1 ∧ pass T ∧ z.2 = 0)

omit [Nonempty J] [DecidableEq I] in
theorem amounts (i : I) (t : ℝ) (f : I → J) (pass : ℝ → Prop) (T : ℝ) :
    adequate pass T (∑ j, M.weightedBid i t j (fibre f j)) ↔
      (T < M.ceiling i t f ∨ (T = M.ceiling i t f ∧ pass T ∧ M.present i t f)) := by
  classical
  have fst : (∑ j, M.weightedBid i t j (fibre f j)).1 = M.ceiling i t f := by
    simp only [Prod.fst_sum,weightedBid,ceiling]
  have snd : (∑ j, M.weightedBid i t j (fibre f j)).2 = 0 ↔ M.present i t f := by
    simp only [Prod.snd_sum,weightedBid,present]
    constructor
    · intro h j
      by_contra no
      have le : (∑ p, if M.attained i t p (fibre f p) then (0:ℤ) else -1) <
          ∑ _p : J, (0:ℤ) := by
        refine sum_lt_sum (fun k _ ↦ ?_) ⟨j,mem_univ _,by simp [no]⟩
        split <;> norm_num
      simp [h] at le
    · intro h
      simp [h]
  unfold adequate
  rw [fst,snd]

/-- A binary search call on an endpoint of a row reduces to branch matching.
The set of marked incidences has exactly the excess size. -/
theorem prefix_matching {i : I} {t T : ℝ} {pass : ℝ → Prop}
    (hq : M.q i ≠ 0) (hr : ∀ j, 0 < M.r j)
    (above : ∀ z, T < z → pass z) (bound : ∀ z, pass z → T ≤ z) :
    ∃ H, small (M.neighbours T) H ∧
      #(trials H) = 2 ^ excess (M.neighbours T) ∧
      (M.prefixTest pass i t ↔ M.possibleAll i t ∧
        ∃ A P, matching (M.neighbours T) H A P ∧
          adequate pass T (weight (M.weightedBid i t) A P)) := by
  obtain ⟨H,h,card⟩ := number (M.neighbours T)
  refine ⟨H,h,card,?_⟩
  rw [M.test_iff hq hr above bound,← assignment_iff _ _ h]
  simp only [mem_neighbours,amounts]

end MaxSim.Model
