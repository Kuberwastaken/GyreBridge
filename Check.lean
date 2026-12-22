import Witness
open Standards Witness

def bytes (file : String) : IO Bytes := do
  return (← IO.FS.readBinFile file).data.toList.map (·.toBitVec)

def readCandidate (p : String) : IO Candidate := do
  return ⟨← bytes (p ++ ".tbs"), ← bytes (p ++ ".der"), ← bytes (p ++ ".sig"), ← bytes (p ++ ".votes")⟩

def main (args : List String) : IO Unit := do
  let raw :: pk :: slot :: names := args | throw (IO.userError "members issuer.raw slot base ...")
  let some n := slot.toNat? | throw (IO.userError "invalid slot")
  unless n < 256 && names.length > 0 do throw (IO.userError "invalid arguments")
  let r ← bytes raw
  let k ← bytes pk
  let mut candidates := #[]
  for name in names do
    let c ← readCandidate name
    unless accept r k (.ofNat 8 n) c do throw (IO.userError s!"rejected {name}")
    IO.println s!"accepted {name} in slot {n}"
    candidates := candidates.push c
  for x in candidates do
    for y in candidates do
      let some (i,j) := extract x y | throw (IO.userError "missing quorum")
      if x.msg != y.msg then
        IO.println s!"CONFLICT: same slot, different TBS, common member indices {i.val} {j.val}"
