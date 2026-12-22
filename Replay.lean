import Gate

open Standards Standards.Pkix Standards.X690 Standards.Rfc9881 GyreBridge

def artifactOK (leaf msg sig : Bytes) : Option Bool := do
  let cert : SIGNED ← decode leaf
  let .sequence (_ :: _ :: _ :: _ :: _ :: _ :: spki :: _) := cert.toBeSigned | return false
  let info : SubjectPublicKeyInfo ← ofValue spki
  let key ← info.publicKey Algorithm
  let _ := key.algorithm.parameters
  let some σ := octets _ (bitsOfBytesMsb sig) | return false
  Fips204.ML_DSA.Verify key.key (Fips204.BytesToBits msg) σ []

def readBytes (file : String) : IO Bytes := do
  return (← IO.FS.readBinFile file).data.toList.map (·.toBitVec)

def toggleLast (xs : Bytes) := xs.modify (xs.length - 1) (· ^^^ 1)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected evidence directory")
  let pk ← readBytes (dir ++ "/issuer.spki")
  let mut leaf : Bytes := []
  for name in ["root", "leaf"] do
    let base := dir ++ "/" ++ name
    let der ← readBytes (base ++ ".der")
    let tbs ← readBytes (base ++ ".tbs")
    let sig ← readBytes (base ++ ".sig")
    unless checkSigned pk der tbs sig == some true do
      throw (IO.userError s!"{name} failed")
    IO.println s!"{name}: DER decoded, TBS and signature matched, release accepted"
    unless checkSigned pk (toggleLast der) tbs (toggleLast sig) == some false do
      throw (IO.userError s!"{name} wrong rejection")
    if checkSigned pk (der ++ [0]) tbs sig == some true ||
       checkSigned pk der (toggleLast tbs) sig == some true then
      throw (IO.userError "mismatched envelope accepted")
    IO.println s!"{name}: changed signature, trailing byte and mismatched TBS rejected"
    if name == "leaf" then leaf := der
  let msg ← readBytes (dir ++ "/artifact")
  let sig ← readBytes (dir ++ "/artifact.sig")
  unless artifactOK leaf msg sig == some true && artifactOK leaf (toggleLast msg) sig == some false do
    throw (IO.userError "artifact check failed")
  IO.println "leaf key extracted from certificate, artifact verified, changed artifact rejected"
