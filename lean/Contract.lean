import MaxSim

/-! External statement checks, imported without opening the proof files in the checker.
These are type assertions. The algorithm acts on whole token columns. -/
open MaxSim Finset RealInnerProductSpace
noncomputable section
namespace Contract

section Pivotal
variable {I D J B E : Type} [Fintype I] [Fintype D] [LinearOrder D]
  [Fintype J] [Nonempty J] [Nontrivial J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Direct statement with both quantifiers over worlds, no witness-selection assumptions. -/
example (M : Model I J E) (wins : ℝ → Prop) (hw : Monotone wins)
    (q : ∀ i, M.q i ≠ 0) (r : ∀ j, 0 < M.r j) (j : J) :
    (∃ X Y : J → E, (∀ p, ‖X p - M.c p‖ ≤ M.r p) ∧
      (∀ p, ‖Y p - M.c p‖ ≤ M.r p) ∧ (∀ p, p ≠ j → X p = Y p) ∧
      wins (M.score X) ∧ M.score Y < M.score X) ↔
    (∃ i, ∃ X : J → E, (∀ p, ‖X p - M.c p‖ ≤ M.r p) ∧ wins (M.score X) ∧
      ∀ p, M.upper i j < M.upper i p → ⟪M.q i,X p⟫ < M.upper i j) :=
  M.needed_iff wins hw q r j

example [FiniteDimensional ℝ E] {P : D → Type}
    [∀ d, Fintype (P d)] [∀ d, Nonempty (P d)] [∀ d, Nontrivial (P d)]
    (M : ∀ d, Model I (P d) E) (k : ℕ) (block : ∀ d, P d → B)
    (hq : ∀ d i, (M d).q i ≠ 0) (hr : ∀ d j, 0 < (M d).r j) :
    ∃ v, Ranking.floors M v ∧ ∀ read : Set B,
      (∀ X Y : (∀ d, P d → E), (∀ d, (M d).feasible (X d)) →
        (∀ d, (M d).feasible (Y d)) → (∀ d j, block d j ∈ read → X d j = Y d j) →
        Ranking.output k (fun d ↦ (M d).score (X d)) =
        Ranking.output k (fun d ↦ (M d).score (Y d))) ↔
      {b | ∃ d j i, block d j = b ∧
        (M d).prefixTest (Ranking.pass k v d) i ((M d).upper i j)} ⊆ read :=
  Ranking.exact_batch M k block hq hr

example (K : Body E) :
    K.smooth ↔ ∀ q v d : E, q ≠ 0 → v ≠ 0 → ∀ T : ℝ,
      let P := K.pair q v d
      P.needed (fun z ↦ T ≤ z) true ↔
        ∃ i, P.prefixTest (fun z ↦ T ≤ z) i (P.upper i true) :=
  K.sharp

example (M : Shape I J E) (T : ℝ) (hq : ∀ i, M.q i ≠ 0) (j : J) :
    M.needed (fun z ↦ T < z) j ↔ ∃ i, M.prefixTest (fun z ↦ T < z) i (M.upper i j) :=
  M.strict_iff T hq j

example (M : Model I J E) (T : ℝ) (r : ∀ j, 0 ≤ M.r j)
    (d : ∀ j, #(M.neighbours T j) ≤ 2) :
    (∃ X, M.feasible X ∧ T ≤ M.score X) ↔
      ∃ f b, ((∀ i, M.edge T i (f i)) ∧ Function.Injective (fun i ↦ (f i,b i))) ∧
        T ≤ M.totalHi - M.cost T f b :=
  M.two_slots r d (fun z ↦ T ≤ z) (fun _ _ h v ↦ le_trans v h) (fun _ h ↦ h)

end Pivotal

section Reduction
open MaxSim.Cubic MaxSim.Frame MaxSim.SAT
open scoped Classical
variable {n m : ℕ} (A : CNF n m)

example :
    let F := gadget A
    let M := F.model
    let s := Fintype.card (R n m)
    let z := 2147483648 * s^18
    let d : ℝ := 1 / (16777216 * (s:ℝ)^9)
    let t := ∑ i, ⟪M.q i,opp (R n m)⟫
    s = (n+1)*(8*(m+1)) + m ∧
    Fintype.card (C n m) = 6*(n+1)*(m+1) ∧
    0 < d ∧
    (∀ i, ‖M.q i‖ = 1 ∧ MaxSim.Frame.height (M.q i) z) ∧
    (∀ j, M.r j = 1/4 ∧ ‖M.c j‖ ≤ 1/4 ∧ MaxSim.Frame.height (M.c j) z) ∧
    (‖opp (R n m)‖ ≤ 1 ∧ MaxSim.Frame.height (opp (R n m)) z) ∧
    (∀ j, #(M.neighbours t j) = 3) ∧
    (∀ i, #(univ.filter fun j ↦ M.edge t i j) ≤ 3) ∧
    (∀ i j, M.edge t i j ↔ hit3 A i j) ∧
    ((∃ x : Fin (n+1) → Bool, ∀ i, ∃ k, x (A i k).1 = (A i k).2) →
      ∃ X, M.feasible X ∧ t + d < M.score X) ∧
    (¬satisfiable A → ∀ X, M.feasible X → M.score X < t - d) ∧
    (∀ X, M.feasible X → ∀ j, X j = M.c j → M.score X < t - d) ∧
    (∀ read, determines A read ↔ (satisfiable A → read = Set.univ)) :=
  Cubic.reduction A

example : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6

example (i : R n m) :
    ∀ l : Fin 6, ((queryPacket i).den : ℝ) * (gadget A).model.q i l =
      ((queryPacket i).num l : ℝ) := (query_correct A i).2.2.2

example (p : C n m) :
    ∀ l : Fin 6, ((centrePacket A p).den : ℝ) * (gadget A).model.c p l =
      ((centrePacket A p).num l : ℝ) := (centre_correct A p).2.2.2

example (b : ℕ) : within A b ↔ (satisfiable A → Fintype.card (C n m) ≤ b) :=
  Cubic.depth A b

example {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (nw : ∀ t, 0 ≤ w t) (tot : ∑ t, w t = 1)
    (tree : Ω → Strategy (C n m)) (δ : ℝ)
    (risk : ∀ X, (gadget A).model.feasible X → ∑ t, w t * error A X (tree t) ≤ δ)
    {X : C n m → V} (hx : (gadget A).model.feasible X) (h : wins A X) :
    (1-2*δ) * Fintype.card (C n m) ≤ ∑ t, w t * (#(Strategy.looks X (tree t)) : ℝ) :=
  Cubic.randomized A w nw tot tree δ risk hx h

end Reduction
end Contract

namespace FiveContract

open MaxSim.Cubic MaxSim.SAT MaxSim.Tracks
open scoped Classical
variable {n m : ℕ}

example (A : CNF n m) (hm : 0 < m) :
    let P : Model (R n m) (C n m) (EuclideanSpace ℝ (Fin 5)) := instance5 A
    let M := Fintype.card (R n m)
    let t := ∑ i, ⟪P.q i,opponent n m⟫
    let Δ := 1 / (524288*(M:ℝ)^5)
    M = (n+1)*(8*(m+1))+m ∧
    Fintype.card (C n m) = 6*(n+1)*(m+1) ∧
    0 < Δ ∧
    (∀ i, ‖P.q i‖ = 1 ∧ correct n m (emitQ i) (P.q i)) ∧
    (∀ j, P.r j = 1/4 ∧ ‖P.c j‖ ≤ 1/4 ∧ correct n m (emitC A j) (P.c j)) ∧
    (‖opponent n m‖ ≤ 1 ∧ correct n m (emitR n m) (opponent n m)) ∧
    (∀ j, #(P.neighbours t j) = 3) ∧
    (∀ i, #(univ.filter fun j ↦ P.edge t i j) ≤ 3) ∧
    (∀ i j, P.edge t i j ↔ hit3 A i j) ∧
    ((∃ x : Fin (n+1) → Bool, ∀ i, ∃ k, x (A i k).1 = (A i k).2) →
        ∃ X, P.feasible X ∧ t + Δ < P.score X) ∧
    (¬satisfiable A → ∀ X, P.feasible X → P.score X < t - Δ) ∧
    (∀ X, P.feasible X → ∀ j, X j = P.c j → P.score X < t - Δ) ∧
    (∀ j, P.needed (t < ·) j ↔ satisfiable A) ∧
    (∀ j, (∃ i, P.prefixTest (t < ·) i (P.upper i j)) ↔ satisfiable A) ∧
    (∀ read, knows A read ↔ (satisfiable A → read = Set.univ)) :=
  MaxSim.Tracks.five_reduction A hm

example (p : Packet5) (x : W) :
    correct n m p x ↔ (0 < p.den ∧ p.den ≤ 134217728 * ((n+1)*(8*(m+1))+m)^9 ∧
      (∀ i, |p.num i| ≤ ((134217728 * ((n+1)*(8*(m+1))+m)^9:ℕ):ℤ)) ∧
      ∀ i, (p.den:ℝ) * x i = (p.num i:ℝ)) := Iff.rfl

end FiveContract

namespace BitContract
open MaxSim.Radical
variable {n k : ℕ} [NeZero n]

example (a : Fin n → ℕ) (B K : ℕ) (lo : ∀ i, 0 < a i) (hi : ∀ i, a i ≤ B^2) (pos : 0 < B)
    (bits : B^2 < 4^k) (rangeOK : K ≤ n*B) :
    let M := problem a k B
    let t := ∑ r, ⟪M.q r, Y (n:=n) B k K⟫
    (∀ i, ‖M.q i‖ = 1) ∧
    (∀ j, ‖M.c j‖ ≤ 1/4) ∧
    ‖Y (n:=n) B k K‖ ≤ 1 ∧
    (∀ i j, M.edge t i j ↔ i.1 = j) ∧
    (∀ j, #(M.neighbours t j) = 2) ∧
    ((∃ X, M.feasible X ∧ t ≤ M.score X) ↔ (K:ℝ) ≤ ∑ i, Real.sqrt (a i)) :=
  compare_roots a B lo hi pos bits K rangeOK

end BitContract

namespace RevisedChecks
open MaxSim.Tracks MaxSim.Cubic

variable {n m : ℕ}

example (A : SAT.CNF n m) (h : SAT.satisfiable A) :
    let v := (Fintype.card (R n m):ℝ)
    IsGreatest {z : ℝ | ∃ X, (instance5 A).feasible X ∧ (instance5 A).score X = z}
      (v*top n m - (v-(Fintype.card (C n m):ℝ)) *
        ((2-Real.sqrt (2+2*north n m^2))/4)) := optimal A h

example (A : SAT.CNF n m) (b : C n m → Bool) (h : Cubic.solves A b) :
    let B := (scale n m:ℝ)
    let t := (B^2-31)/(B^2-1)
    (instance5 A).feasible (world A b t) ∧
      (instance5 A).score (world A b t) = threshold n m := exact_tie A h

example (A : SAT.CNF n m) (b : C n m → Bool) :
    (∑ i : R n m, ⟪Q i,opponent n m⟫) ≤ (instance5 A).score (world A b 1) ↔
    (∀ i, ∃ p, hit3 A i p ∧ b p = shade i) := by
  rw [score_rival]
  exact discrete A b

example (A : SAT.CNF n m) (i : R n m) (j : C n m) :
    discreteEdge A i j ↔ hit3 A i j :=
  (list_screen A i j).trans (screen A i j)

example (A : SAT.CNF n m) (j : C n m) (b d : C n m → Bool)
    (win : threshold n m ≤ (instance5 A).score (world A b 1)) (same : ∀ i, i ≠ j → b i = d i)
    (diff : b j ≠ d j) :
    (instance5 A).score (world A d 1) ≤ threshold n m-17*loss n m/32 :=
  perturb A win j same diff

example (A : SAT.CNF n m) {δ B : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1/2) (h : 0 ≤ B) :
    let w := fun X ↦ threshold n m ≤ (instance5 A).score X
    let c := SAT.satisfiable A → (1-2*δ)*Fintype.card (C n m) ≤ B
    (Reads.Within w (instance5 A).feasible δ B ↔ c) ∧
    (Reads.Within w (fun X ↦ ∃ b, X = world A b 1) δ B ↔ c) :=
  Reads.five_price A lo hi h
end RevisedChecks

namespace FourChecks
open MaxSim.Four
open scoped Classical
variable {n m : ℕ} [NeZero m]

example (A : SAT.CNF n m) :
    let w := wire A
    let P : Model (Row A) (Col A) (EuclideanSpace ℝ (Fin 4)) := model A w
    let M := Fintype.card (Row A)
    let y := rival (param A)
    let T := ∑ i, ⟪P.q i,y⟫
    let Δ := 1/(131072*(M:ℝ)^5)
    M = 11*Fintype.card (Edge A) + 9*Fintype.card (Pos m) + m ∧
    Fintype.card (Col A) = 8*Fintype.card (Edge A) + 7*Fintype.card (Pos m) ∧
    0 < Δ ∧
    (∀ i, ‖P.q i‖ = 1 ∧ Represents M (inputQ A i) (P.q i)) ∧
    (∀ i k, 1/4 < ⟪P.q i,P.q k⟫) ∧
    (∀ j, P.r j = 1/4 ∧ ‖P.c j‖ ≤ 1/4 ∧ Represents M (inputC A w j) (P.c j)) ∧
    (‖y‖ ≤ 1 ∧ Represents M (inputY A) y) ∧
    (∀ i, #(univ.filter fun j ↦ T ≤ P.totalHi - P.rowHi i + P.upper i j) ≤ 3) ∧
    (∀ j, #(univ.filter fun i ↦ T ≤ P.totalHi - P.rowHi i + P.upper i j) = 3) ∧
    (∀ i j, (T ≤ P.totalHi - P.rowHi i + P.upper i j) ↔ j ∈ members A w i) ∧
    (∀ i j, binEdge A w i j ↔ P.edge T i j) ∧
    (SAT.satisfiable A → ∃ b, P.feasible (two A w b) ∧ T+Δ < P.score (two A w b)) ∧
    (¬SAT.satisfiable A → ∀ X, P.feasible X → P.score X < T-Δ) ∧
    (∀ X, P.feasible X → ∀ j, X j = P.c j → P.score X < T-Δ) ∧
    (∀ b, T ≤ P.score (two A w b) ↔ legal A w b) ∧
    (∀ j b d, T ≤ P.score (two A w b) →
      (∀ k, k ≠ j → b k = d k) → b j ≠ d j → P.score (two A w d) < T-Δ) :=
  four_reduction A

example (p : Packet) (x : Space) (M : ℕ) : Represents M p x ↔
    0 < p.den ∧ p.den ≤ 2^50 * M^16 ∧ (∀ i, |p.num i| ≤ ((2^50*M^16:ℕ):ℤ)) ∧
      ∀ i, (p.den:ℝ) * x i = (p.num i:ℝ) := Iff.rfl

example (A : SAT.CNF n m) (w : Wiring A) (i : Row A) (p : Col A) :
    binUpper A w i p = max ⟪query A i,center A w p + (1/4:ℝ) • pole false⟫
      ⟪query A i,center A w p + (1/4:ℝ) • pole true⟫ := rfl

example (A : SAT.CNF n m) {δ B : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1/2) (h : 0 ≤ B) :
    let w := wire A
    let P := model A w
    let hwin := fun X ↦ cutoff A ≤ P.score X
    let c := SAT.satisfiable A → (1-2*δ)*Fintype.card (Col A) ≤ B
    (Reads.Within hwin P.feasible δ B ↔ c) ∧
    (Reads.Within hwin (fun X ↦ ∃ b, X = two A w b) δ B ↔ c) :=
  Reads.four_price A lo hi h

end FourChecks

namespace StrongChecks
open MaxSim.Four
variable {n m : ℕ} [NeZero m] (A : SAT.CNF n m)

example (X : Col A → Space) (inBalls : (model A (wire A)).feasible X)
    (closeToRival : cutoff A - gap (Fintype.card (Row A))/4 ≤
      (model A (wire A)).score X) (p : Col A) :
    ∃ i, (model A (wire A)).row X i = ⟪query A i,X p⟫ ∧
      ∀ j, j ≠ p →
        ⟪query A i,X j⟫ + 3*gap (Fintype.card (Row A))/16 ≤ ⟪query A i,X p⟫ :=
  decisive A _ inBalls closeToRival p

example (X : Col A → Space) (inBalls : (model A (wire A)).feasible X)
    (p : Col A) (h : X p = center A (wire A) p) :
    (model A (wire A)).score X ≤ (model A (wire A)).totalHi - gap (Fintype.card (Row A)) := by
  rw [total]
  exact reset_sharp A _ inBalls p h

example (b : Col A → Bool) (h : legal A (wire A) b) :
    let X := interpolate A (wire A) b (fraction A)
    (model A (wire A)).feasible X ∧ (model A (wire A)).score X = cutoff A :=
  tie_world A _ h

example (b : Col A → Bool) (h : ¬legal A (wire A) b) :
    (model A (wire A)).score (two A (wire A) b) ≤
      (∑ i, binBest A (wire A) i) - gap (Fintype.card (Row A)) :=
  illegal_loss A _ h

end StrongChecks

namespace DigitChecks
open MaxSim.Four
variable {n m : ℕ} [NeZero m] (A : SAT.CNF n m)
example (j : Col A) (s : Bool) :
    let t := inputList A (wire A) j s
    let x := center A (wire A) j + (1/4:ℝ) • pole s
    let h := 2^50 * Fintype.card (Row A)^16
    0 < t.den ∧ t.den ≤ h ∧ (∀ i, |t.num i| ≤ (h:ℤ)) ∧
      ∀ i, (t.den:ℝ) * x i = (t.num i:ℝ) := height_list A _ j s

end DigitChecks
