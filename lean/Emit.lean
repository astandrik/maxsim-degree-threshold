import MaxSim.Executable
import MaxSim.FiveCode

/-! Standalone encoder for the cross-language audit. The imported theorems are pure.
Each input is a positive variable count and a list of three signed integers per clause. -/
open Lean MaxSim MaxSim.SAT MaxSim.Cubic

structure Sample where
  vars : ℕ
  clauses : Array (Array Int)
  deriving FromJson

def packet (p : Packet) : Json :=
  toJson (p.den,(List.finRange 6).map p.num)

def five (p : Tracks.Packet5) : Json :=
  toJson (p.den,(List.finRange 5).map p.num)

def one (x : Sample) : Except String Json := do
  if x.vars == 0 then throw "empty variable set"
  for c in x.clauses do
    if c.size != 3 then throw "not three literals"
    for lit in c do
      if lit == 0 || lit.natAbs > x.vars then throw "invalid literal"
  let n := x.vars-1
  let m := x.clauses.size
  let formula : CNF n m := fun i k ↦
    let z := (x.clauses[i.val]!)[k.val]!
    (⟨(z.natAbs-1) % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩,decide (0 < z))
  let slots : List (Col n m) :=
    (List.finRange (n+1)).flatMap fun v ↦
      (List.finRange (m+1)).flatMap fun h ↦ [(v,h,true),(v,h,false)]
  let cols : List (C n m) :=
    slots.flatMap fun j ↦ (List.finRange 3).map fun k ↦ (j,k)
  let allRows : List (R n m) :=
    cols.map Sum.inr ++ slots.map (fun j ↦ .inl (.inl j)) ++
      (List.finRange m).map (fun i ↦ .inl (.inr i))
  let qr := allRows.map fun i ↦ toJson (number i,packet (queryPacket i))
  let cc := cols.map fun c ↦ packet (centrePacket formula c)
  let qr5 := allRows.map fun i ↦ toJson (number i,five (Tracks.emitQ i))
  let cc5 := cols.map fun c ↦ five (Tracks.emitC formula c)
  let extra := if m == 0 then Json.null else Json.mkObj
    [("query",toJson qr5),("tokens",toJson cc5),("rival",five (Tracks.emitR n m))]
  return Json.mkObj [("query",toJson qr),("tokens",toJson cc),
    ("rival",packet (rivalPacket n m)),("five",extra)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "pass an input JSON file")
  let text ← IO.FS.readFile path
  let items ← IO.ofExcept (do
    let a : Array Sample ← fromJson? (← Json.parse text)
    a.mapM one)
  IO.println (toJson items).compress
