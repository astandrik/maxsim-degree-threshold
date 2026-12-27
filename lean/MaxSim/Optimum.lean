import MaxSim.Anchor

/-! Closed expression for the maximum in satisfiable five-dimensional instances. -/
open Finset RealInnerProductSpace
noncomputable section
namespace MaxSim.Tracks
open MaxSim.SAT MaxSim.Cubic

variable {n m : ℕ} (A : CNF n m)

def valueYes (n m : ℕ) : ℝ := (size n m:ℝ)*top n m -
  ((size n m:ℝ) - (Fintype.card (C n m):ℝ))*cost n m

theorem group_count (f : R n m → C n m) :
    ∑ p, (#(Model.fibre f p):ℝ) = (size n m:ℝ) := by
  have z := sum_fiberwise (univ : Finset (R n m)) f (fun _ ↦ (1:ℝ))
  simpa only [Model.fibre,size,sum_const,nsmul_eq_mul,mul_one,card_univ] using z

theorem value_high {X : C n m → W} {f : R n m → C n m}
    (ok : (instance5 A).feasible X)
    (high : threshold n m - loss n m/4 ≤ (instance5 A).score X)
    (best : ∀ i, (instance5 A).row X i = ⟪Q i,X (f i)⟫) :
    (instance5 A).value f = valueYes n m := by
  have cancel (p : C n m) :
      ∑ i ∈ Model.fibre f p, ((instance5 A).rowHi i - (instance5 A).upper i p) = 0 := by
    apply sum_eq_zero
    intro i h
    have e : f i = p := (mem_filter.mp h).2
    have w := (near A ok high i (f i) (best i)).1
    rw [e] at w
    rw [row_max,upper_hit A w,sub_self]
  have h := (instance5 A).value_decomposition f
  simp only [hi_total,cancel,zero_add,fibre_cost A ok high best] at h
  rw [← sum_mul,sum_sub_distrib,group_count,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold valueYes
  linarith only [h]

theorem enclose {X : C n m → W} (ok : (instance5 A).feasible X)
    (high : threshold n m-loss n m/4 ≤ (instance5 A).score X) :
    (instance5 A).score X ≤ valueYes n m ∧
      ∃ Y, (instance5 A).feasible Y ∧ valueYes n m ≤ (instance5 A).score Y := by
  choose f best using fun i ↦ (instance5 A).row_winner X i
  rw [← value_high A ok high best]
  refine ⟨?_,(instance5 A).value_lb (fun _ ↦ by change (0:ℝ) ≤ 1/4; norm_num) f⟩
  unfold Model.score
  simp_rw [best]
  exact (instance5 A).value_ub f ok

theorem optimal (sat : satisfiable A) :
    IsGreatest {z : ℝ | ∃ X, (instance5 A).feasible X ∧ (instance5 A).score X = z}
      ((size n m:ℝ)*top n m - ((size n m:ℝ) - (Fintype.card (C n m):ℝ)) *
        ((2 - Real.sqrt (2 + 2*north n m^2))/4)) := by
  obtain ⟨X,h,v⟩ := yes A sat
  have g := (loss_bounds n m).1
  obtain ⟨a,Y,fy,b⟩ := enclose A h (by linarith)
  have ub (Z) (fz : (instance5 A).feasible Z) : (instance5 A).score Z ≤ valueYes n m := by
    rcases le_total (threshold n m - loss n m/4) ((instance5 A).score Z) with high|low
    · exact (enclose A fz high).1
    · linarith
  refine ⟨⟨Y,fy,le_antisymm (ub Y fy) b⟩,?_⟩
  rintro z ⟨Z,fz,rfl⟩
  exact ub Z fz

end MaxSim.Tracks
