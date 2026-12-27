import MaxSim.ListBits

/-! Executable four-dimensional encoder. Labels are descriptive only.
No clause-truth assignment, target graph or wiring witnesses are read. -/
open Lean MaxSim MaxSim.Four
structure Case4 where
  vars : ℕ
  clauses : Array (Array Int)
  deriving FromJson

def packet (p : Packet) : Json := toJson (p.den,(List.finRange 4).map p.num)

variable {n m : ℕ} (A : SAT.CNF n m)
def btag : Block A → List ℕ
  | .inl v => [ix v]
  | .inr e => [ix e.val.1,ix e.val.2]

def stag : Port A → List ℕ
  | .inl v => [ix v]
  | .inr (d,b) => [ix d.val.1,ix d.val.2,b.toNat]

def column : Col A → List ℕ
  | .inl v => [0,ix v]
  | .inr (.inl (s,b)) => [1,b.toNat] ++ stag A s
  | .inr (.inr ((z,l),b)) => [2,l.toNat,b.toNat] ++ btag A z

def row : Row A → List ℕ
  | .inl (.inl s) => [0] ++ stag A s
  | .inl (.inr (.inl z)) => [1] ++ btag A z
  | .inl (.inr (.inr ((z,l),k))) => [2,l.toNat,k.toNat] ++ btag A z
  | .inr (.inl i) => [3,i.val]
  | .inr (.inr (.inl s)) => [4] ++ stag A s
  | .inr (.inr (.inr (z,l))) => [5,l.toNat] ++ btag A z

def encode4 : Json :=
  let w := wire A
  let cols := (enumAll (Col A)).map fun j ↦ toJson (column A j,packet (inputC A w j))
  let lists := (enumAll (Col A)).map fun j ↦
    toJson (column A j,[packet (inputList A w j false),packet (inputList A w j true)])
  let rows := (enumAll (Row A)).map fun i ↦ toJson (row A i,num A i + 1,packet (inputQ A i))
  Json.mkObj [("query",toJson rows),("tokens",toJson cols),("lists",toJson lists),
    ("rival",packet (inputY A))]

def readCase (x : Case4) : Except String Json := do
  if x.vars == 0 || x.clauses.size == 0 then throw "nonempty formula required"
  for c in x.clauses do
    if c.size != 3 then throw "expected triples"
    for l in c do
      if l == 0 || l.natAbs > x.vars then throw "invalid literal"
  let v := x.vars-1
  let k := x.clauses.size
  let formula : SAT.CNF v k := fun i j ↦
    let z := (x.clauses[i.val]!)[j.val]!
    (⟨(z.natAbs-1) % (v+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,decide (0 < z))
  return encode4 formula

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "group of finite CNFs required")
  let text ← IO.FS.readFile path
  let a : Array Case4 ← IO.ofExcept (do fromJson? (← Json.parse text))
  IO.println (toJson (← IO.ofExcept (a.mapM readCase))).compress
