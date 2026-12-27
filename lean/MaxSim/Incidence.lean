import MaxSim.Logic

/-! Extract the consecutive pair and the single negative row of every column. -/
open Finset
namespace MaxSim.Four
variable {n m : ℕ} (A : SAT.CNF n m)
def mid (t : Block A) : Plus A := .inr (.inl t)
def rim (z : Ends A) (h : Bool) : Plus A := .inr (.inr (z,h))

def duo : Col A → Plus A × Plus A
  | .inl r => (rim A (.inl r,false) true,mid A (.inl r))
  | .inr (.inl (.inl r,false)) => (mid A (.inl r),.inl (.inl r))
  | .inr (.inl (.inl r,true)) => (.inl (.inl r),rim A (.inl r,true) true)
  | .inr (.inl (.inr (e,false),false)) => (rim A (.inr e,false) true,.inl (.inr (e,false)))
  | .inr (.inl (.inr (e,false),true)) => (.inl (.inr (e,false)),mid A (.inr e))
  | .inr (.inl (.inr (e,true),true)) => (mid A (.inr e),.inl (.inr (e,true)))
  | .inr (.inl (.inr (e,true),false)) => (.inl (.inr (e,true)),rim A (.inr e,true) true)
  | .inr (.inr (z,_)) =>
    if z.2 then (rim A z true,rim A z false) else (rim A z false,rim A z true)

def single (w : Wiring A) : Col A → Minus A
  | .inl r => .inl r.1
  | .inr (.inl (s,b)) => .inr (.inl (if b then w.step.symm s else s))
  | .inr (.inr (z,_)) => .inr (.inr z)

theorem minus_link (w : Wiring A) (i : Minus A) (p : Col A) :
    p ∈ negative A w i ↔ i = single A w p := by
  rw [eq_comm (a := i)]
  rcases p with ⟨k,t⟩|⟨s,b⟩|⟨z,d⟩
  · rcases i with a|v|q
    · fin_cases t <;> simp [negative,term,single]
    · simp [negative,mark,single]
    · simp [negative,aux,single]
  · rcases i with a|v|q
    · simp [negative,term,single]
    · cases b <;> simp [negative,mark,single,Equiv.symm_apply_eq]
    · simp [negative,aux,single]
  · rcases i with a|v|q
    · simp [negative,term,single]
    · simp [negative,mark,single]
    · cases d <;> simp [negative,aux,single]

theorem plus_link (i : Plus A) (p : Col A) :
    p ∈ positive A i ↔ i = (duo A p).1 ∨ i = (duo A p).2 := by
  rw [eq_comm (a := i),eq_comm (a := i)]
  rcases p with r|⟨k|⟨e,b⟩,t⟩|⟨⟨z,h⟩,d⟩
  all_goals try cases b
  all_goals try cases t
  all_goals try cases h
  all_goals simp only [duo,rim,mid, Bool.false_eq_true,↓reduceIte]
  all_goals rcases i with s|((u|l)|⟨z',v⟩)
  all_goals try cases v
  all_goals simp only [positive,mem_insert,mem_singleton,aux,term,mark,Sum.inl.injEq,
    Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq,false_or,or_false,
    Bool.false_eq_true,and_true,and_false]
  all_goals rcases z' with ⟨a|f,x⟩
  all_goals cases x
  all_goals simp [endpoint,term,mark]
  all_goals grind

end MaxSim.Four
