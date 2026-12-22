import Witness
namespace Witness
open Standards

structure Report where
  i : Id
  j : Id
  left : Bytes
  right : Bytes
  il : Bytes
  ir : Bytes
  jl : Bytes
  jr : Bytes

def verifyReport (raw pk : Bytes) (slot : Byte) (p : Report) : Bool :=
  let check := attest (key raw) pk slot
  key raw p.i != key raw p.j && p.left != p.right &&
  check p.left p.i p.il && check p.right p.i p.ir &&
  check p.left p.j p.jl && check p.right p.j p.jr

def proofAt (c : Candidate) (i : Id) : Bytes :=
  match omitted c.votes with
  | none => []
  | some a => receipt c.votes a i

def buildReport (pk : Bytes) (slot : Byte) (x y : Candidate) : Option Report := do
  let (i,j) ← extract x y
  let l := commitment pk slot x.msg
  let r := commitment pk slot y.msg
  if l == r then none else
    return ⟨i,j,l,r,proofAt x i,proofAt y i,proofAt x j,proofAt y j⟩

theorem retrieve {raw pk slot c i} (h : witnessed raw pk slot c i) :
    attest (key raw) pk slot (commitment pk slot c.msg) i (proofAt c i) = true := by
  obtain ⟨a,ha,_,hv⟩ := h
  simpa only [vote,proofAt,ha] using hv

/-- Every accepted pair with distinct commitments yields an independently checkable report. -/
theorem report_complete {raw pk slot x y}
    (hx : accept raw pk slot x = true) (hy : accept raw pk slot y = true)
    (diff : commitment pk slot x.msg ≠ commitment pk slot y.msg) :
    ∃ p, buildReport pk slot x y = some p ∧ verifyReport raw pk slot p = true := by
  obtain ⟨i,j,he,ne,⟨xi,yi⟩,xj,yj⟩ := extract_sound hx hy
  refine ⟨⟨i,j,commitment pk slot x.msg,commitment pk slot y.msg,
    proofAt x i,proofAt y i,proofAt x j,proofAt y j⟩,?_,?_⟩
  · simp [buildReport, he, diff]
  · simp [verifyReport, ne, diff, retrieve xi, retrieve yi, retrieve xj, retrieve yj]

theorem report_sound {raw pk slot p} (h : verifyReport raw pk slot p = true) :
    key raw p.i ≠ key raw p.j ∧ p.left ≠ p.right ∧
    attest (key raw) pk slot p.left p.i p.il = true ∧
    attest (key raw) pk slot p.right p.i p.ir = true ∧
    attest (key raw) pk slot p.left p.j p.jl = true ∧
    attest (key raw) pk slot p.right p.j p.jr = true := by
  simpa [verifyReport, and_assoc] using h

theorem no_report_same_message {pk slot} {x y : Candidate} (h : x.msg = y.msg) :
    buildReport pk slot x y = none := by
  cases he : extract x y <;> simp [buildReport,he,h]

#print axioms report_complete
#print axioms report_sound
#print axioms no_report_same_message
end Witness
