import Gate
namespace Witness
open Standards Standards.Fips204
abbrev Id := Fin 4
abbrev Roster := Id → Bytes
def key (raw : Bytes) : Roster := fun i => (raw.drop (2592*i.val)).take 2592
def distinct (r : Roster) : Bool :=
  decide (∀ i j : Id, i ≠ j → r i ≠ r j)

def issuer (pk : Bytes) : Bytes :=
  [48,130,7,178,48,11,6,9,96,134,72,1,101,3,4,3,18,3,130,7,161,0] ++ pk

def commitment (pk : Bytes) (slot : Byte) (m : Bytes) : Bytes := (H (pk ++ slot :: m) 64).toList

def attest (r : Roster) (pk : Bytes) (slot : Byte) (d : Bytes) (i : Id) (s : Bytes) : Bool :=
  let _ := ML_DSA_87
  let ctx : Bytes := [71,66,50,slot] ++ (H pk 32).toList
  LengthChecked (fun p σ => ML_DSA.Verify p (BytesToBits d) σ ctx) (r i) s == some true

def vote (r : Roster) (pk : Bytes) (slot : Byte) (m : Bytes) :=
  attest r pk slot (commitment pk slot m)

/-- IDs are sorted. The omitted member indexes the four possible quorums. -/
def omitted (v : Bytes) : Option Id :=
  match (v[0]? : Option Byte), (v[4628]? : Option Byte), (v[9256]? : Option Byte) with
  | some 1, some 2, some 3 => some 0
  | some 0, some 2, some 3 => some 1
  | some 0, some 1, some 3 => some 2
  | some 0, some 1, some 2 => some 3
  | _, _, _ => none

def receipt (v : Bytes) (a i : Id) : Bytes :=
  (v.drop (1 + 4628 * (if i < a then i.val else i.val - 1))).take 4627

def quorum (r : Roster) (pk : Bytes) (slot : Byte) (m v : Bytes) : Bool :=
  match omitted v with
  | none => false
  | some a => decide (∀ i : Id, i ≠ a → vote r pk slot m i (receipt v a i) = true)

structure Candidate where
  msg : Bytes
  der : Bytes
  sig : Bytes
  votes : Bytes

def accept (raw pk : Bytes) (slot : Byte) (c : Candidate) : Bool :=
  raw.length == 10368 && pk.length == 1952 && distinct (key raw) &&
  c.votes.length == 13884 && quorum (key raw) pk slot c.msg c.votes &&
  checkSigned (issuer pk) c.der c.msg c.sig == some true

theorem sound {raw pk slot c} (h : accept raw pk slot c = true) :
    checkSigned (issuer pk) c.der c.msg c.sig = some true ∧
    (∀ i j, i ≠ j → key raw i ≠ key raw j) ∧
    ∃ a, omitted c.votes = some a ∧ ∀ i, i ≠ a →
      vote (key raw) pk slot c.msg i (receipt c.votes a i) = true := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq, distinct, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,hd⟩,_⟩,hq⟩,hs⟩ := h
  refine ⟨hs,hd,?_⟩
  cases e : omitted c.votes with
  | none => simp [quorum,e] at hq
  | some a => exact ⟨a,rfl,by simpa [quorum,e] using hq⟩

def both (a b i : Id) : Bool := i != a && i != b

/-- A concrete deterministic selector, also used by the command line. -/
def select (a b : Id) : Id × Id :=
  let rest := ([0,1,2,3] : List Id).filter (both a b)
  (rest[0]?.getD 0, rest[1]?.getD 0)

theorem overlap : ∀ a b : Id, let (i,j) := select a b
    i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by decide +kernel

def extract (x y : Candidate) : Option (Id × Id) := do
  return select (← omitted x.votes) (← omitted y.votes)

def witnessed (raw pk : Bytes) (slot : Byte) (c : Candidate) (i : Id) : Prop :=
  ∃ a, omitted c.votes = some a ∧ i ≠ a ∧
    vote (key raw) pk slot c.msg i (receipt c.votes a i) = true

theorem extract_sound {raw pk slot x y}
    (hx : accept raw pk slot x = true) (hy : accept raw pk slot y = true) :
    ∃ i j, extract x y = some (i,j) ∧ key raw i ≠ key raw j ∧
      (witnessed raw pk slot x i ∧ witnessed raw pk slot y i) ∧
      (witnessed raw pk slot x j ∧ witnessed raw pk slot y j) := by
  obtain ⟨_,d,a,ha,h⟩ := sound hx
  obtain ⟨_,_,b,hb,g⟩ := sound hy
  have ov := overlap a b
  cases e : select a b with
  | mk i j =>
    rw [e] at ov
    obtain ⟨ne,ia,ib,ja,jb⟩ := ov
    exact ⟨i,j,by simp [extract,ha,hb,e],d i j ne,
      ⟨⟨a,ha,ia,h i ia⟩,⟨b,hb,ib,g i ib⟩⟩,⟨a,ha,ja,h j ja⟩,⟨b,hb,jb,g j jb⟩⟩

theorem agreement {raw pk slot x y}
    (hx : accept raw pk slot x = true) (hy : accept raw pk slot y = true)
    (exception : Id)
    (consistent : ∀ i, i ≠ exception → witnessed raw pk slot x i →
      witnessed raw pk slot y i → x.msg = y.msg) : x.msg = y.msg := by
  obtain ⟨i,j,_,ne,⟨xi,yi⟩,xj,yj⟩ := extract_sound hx hy
  by_cases e : i = exception
  · exact consistent j (by intro eq; rw [e,eq] at ne; contradiction) xj yj
  exact consistent i e xi yi

#print axioms sound
#print axioms extract_sound
#print axioms agreement
end Witness
