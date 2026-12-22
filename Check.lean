import Wire
import Chain
open Standards Witness

def bytes (file : String) : IO Bytes := do
  return (← IO.FS.readBinFile file).data.toList.map (·.toBitVec)

def readCandidate (p : String) : IO Candidate := do
  return ⟨← bytes (p ++ ".tbs"), ← bytes (p ++ ".der"), ← bytes (p ++ ".sig"), ← bytes (p ++ ".votes")⟩

def checked (raw pk : Bytes) (slot : Byte) (name : String) : IO Candidate := do
  let c ← readCandidate name
  unless accept raw pk slot c do throw (IO.userError s!"rejected {name}")
  IO.println s!"accepted {name} in slot {slot.toNat}"
  return c

def audit (r k : Bytes) (s : Byte) (b : Bytes) : IO Unit := do
  let some p := parseReport b | throw (IO.userError "invalid report layout")
  unless verifyReport r k s p do throw (IO.userError "invalid evidence")
  IO.println s!"verified distinct approvals under member indices {p.i.val} {p.j.val}"

def main (args : List String) : IO Unit := do
  if let [raw,pk,"bundle",dir,msg] := args then
    let root ← readCandidate (dir ++ "/root")
    let leaf ← readCandidate (dir ++ "/leaf")
    unless Chain.bundle (← bytes raw) (← bytes pk) root leaf (← bytes msg) (← bytes (dir ++ "/artifact.sig")) do
      throw (IO.userError "bundle rejected")
    IO.println "bundle accepted: pinned issuer, two witnessed certificates and signed artifact"
    return
  let raw :: pk :: slot :: action := args | throw (IO.userError "members issuer.raw slot action")
  let some n := slot.toNat? | throw (IO.userError "invalid slot")
  let r ← bytes raw
  let k ← bytes pk
  unless n < 256 && r.length == 10368 && k.length == 1952 && distinct (key r) do
    throw (IO.userError "invalid slot or pins")
  let s : Byte := .ofNat 8 n
  match action with
  | ["check", name] => discard (checked r k s name)
  | ["audit", file] => audit r k s (← bytes file)
  | ["compare", a, b, file] =>
    if ← System.FilePath.pathExists file then throw (IO.userError "output exists")
    let x ← checked r k s a
    let y ← checked r k s b
    let some p := buildReport k s x y | do
      unless x.msg == y.msg do throw (IO.userError "distinct messages with indistinguishable commitments")
      IO.println "same TBS, no report"
      return
    let wire := encodeReport p
    audit r k s wire
    IO.FS.writeBinFile file ⟨(wire.map .ofBitVec).toArray⟩
  | _ => throw (IO.userError "expected check BASE, compare A B OUTPUT, or audit REPORT")
