import Standards.Basic

/-!
# ITU-T X.690, ASN.1 encoding rules (February 2021)

The part of the Distinguished Encoding Rules (DER) that keys, signatures, algorithm identifiers and certificates use.
The text defines encodings only, so `decode` is whatever inverts `encode`: it reads a value and keeps it if its
encoding is the input. The rules that depend on the type of a value, and not on its tags alone, are in the last part.
The numbers of the universal tags are those of X.680 (July 2002), Tables 1 and 6.
-/
namespace Standards.X690

/-- 6.3: `S₁` is greater than `S₂`. -/
def greater : (S₁ S₂ : Bytes) → Bool
  | [], _ => false
  -- a.
  | _ :: _, [] => true
  -- b.
  | x :: S₁, y :: S₂ => if x = y then greater S₁ S₂ else x > y

/-- 8.19: the components of an object identifier. -/
abbrev OID := List Nat

/-- 8.23.3 and 8.25: the numbers `x` of the restricted character string types, UTCTime and GeneralizedTime. -/
abbrev StringTag := {x : Fin 31 // x = 12 ∨ 18 ≤ x ∧ x ≤ 28 ∨ x = 30}

/-- 3.4: a value with its tags. `sequence` serves for SEQUENCE and SEQUENCE OF, and `set` for SET and SET OF, with
the components in the order of the encoding. A character string or a time is kept as octets. Under the
context-specific tag `[n]` only the type tells what the contents mean, so they are kept as octets (`primitive`) or
values (`constructed`). -/
inductive Value
  | boolean (b : Bool)
  | integer (i : Int)
  | bitString (x : Bits)
  | octetString (x : Bytes)
  | null
  | oid (components : OID)
  | sequence (components : List Value)
  | set (components : List Value)
  | string (x : StringTag) (octets : Bytes)
  | primitive (n : Fin 31) (contents : Bytes)
  | constructed (n : Fin 31) (components : List Value)

/-- 8.14.3: the explicit tag `[n]`. -/
@[match_pattern] abbrev Value.tagged (n : Fin 31) (base : Value) : Value := .constructed n [base]

mutual
/-- 1: equality of values, which Lean does not derive for this type. -/
def Value.equal : Value → Value → Bool
  | .boolean a, .boolean b | .integer a, .integer b | .bitString a, .bitString b | .octetString a, .octetString b
  | .oid a, .oid b => a = b
  | .null, .null => true
  | .sequence a, .sequence b | .set a, .set b => equalAll a b
  | .string x a, .string y b => x = y && a = b
  | .primitive m a, .primitive n b => m = n && a = b
  | .constructed m a, .constructed n b => m = n && equalAll a b
  | _, _ => false
def equalAll : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => a.equal b && equalAll as bs
  | _, _ => false
end

mutual
theorem Value.equal_iff : ∀ a b : Value, a.equal b ↔ a = b
  | .sequence a, b | .set a, b | .constructed _ a, b => by cases b <;> simp [Value.equal, equalAll_iff a]
  | .boolean _, b | .integer _, b | .bitString _, b | .octetString _, b | .null, b | .oid _, b | .string .., b
  | .primitive .., b => by cases b <;> simp [Value.equal]
theorem equalAll_iff : ∀ a b : List Value, equalAll a b ↔ a = b
  | [], b => by cases b <;> simp [equalAll]
  | a :: as, b => by cases b <;> simp [equalAll, a.equal_iff, equalAll_iff as]
end

instance : DecidableEq Value := fun a b => decidable_of_iff _ (a.equal_iff b)

/-! ## Encoding -/

/-- 8.1.2.2, 8.1.2.5 and 10.2. -/
def Value.identifier : Value → Byte
  | boolean _ => 0x01
  | integer _ => 0x02
  | bitString _ => 0x03
  | octetString _ => 0x04
  | null => 0x05
  | oid _ => 0x06
  | sequence _ => 0x30
  | set _ => 0x31
  | string x _ => .ofNat 8 x
  | primitive n _ => 0x80 + .ofNat 8 n
  | constructed n _ => 0xa0 + .ofNat 8 n

/-- 8.1.3.5 and 10.1: an unsigned binary integer in the fewest octets, and in at least one. -/
def unsigned (n : Nat) : Bytes :=
  if n < 256 then [.ofNat 8 n] else unsigned (n / 256) ++ [.ofNat 8 n]

/-- 8.1.3.4, 8.1.3.5 and 10.1. There are no length octets for `256 ^ 126` octets or more. -/
def lengthOctets (L : Nat) : Option Bytes :=
  if L ≤ 127 then some [.ofNat 8 L]
  else if (unsigned L).length ≤ 126 then some ((0x80 + .ofNat 8 (unsigned L).length) :: unsigned L)
  else none

/-- 8.3.2 and 8.3.3. The division rounds down. -/
def twosComplement (i : Int) : Bytes :=
  if -128 ≤ i ∧ i < 128 then [.ofInt 8 i] else twosComplement (i / 256) ++ [.ofInt 8 i]
termination_by i.natAbs

/-- 8.6.2 and 11.2.1. -/
def bitStringContents (x : Bits) : Bytes :=
  let unused := -x.length mod 8
  .ofNat 8 unused :: bytesOfBitsMsb (first (8 * ceilDiv x.length 8) (x ++ zeros unused) (by
    simp [unused, ceilDiv, Standards.mod]; omega))

/-- 8.19.2, where `bit8` is for the last octet. -/
def subidentifier (n : Nat) (bit8 : Byte := 0) : Bytes :=
  if n < 128 then [bit8 + .ofNat 8 n] else subidentifier (n / 128) 0x80 ++ [bit8 + .ofNat 8 (n % 128)]

/-- 8.19.3 to 8.19.5. A list outside the ranges in the note to 8.19.4 is no object identifier. -/
def oidContents : OID → Option Bytes
  | X :: Y :: rest =>
    if X ≤ 2 ∧ (X ≤ 1 → Y ≤ 39) then some (((X * 40 + Y) :: rest).flatMap (subidentifier ·)) else none
  | _ => none

/-- 8.1.1.1. -/
def encoding (identifier : Byte) (contents : Bytes) : Option Bytes := do
  return identifier :: (← lengthOctets contents.length) ++ contents

mutual
/-- 8.1.4, with 8.2.2, 8.7.2, 8.8.2, 8.9.2, 8.10.2, 8.11.2, 8.12.2, 8.23.3 and 11.1. -/
def Value.contents : Value → Option Bytes
  | .boolean b => some [if b then 0xff else 0]
  | .integer i => some (twosComplement i)
  | .bitString x => some (bitStringContents x)
  | .octetString x | .string _ x | .primitive _ x => some x
  | .null => some []
  | .oid components => oidContents components
  | .sequence components | .set components | .constructed _ components => encodeAll components

/-- 8.10.3: the encodings of the values, in order. -/
def encodeAll : List Value → Option Bytes
  | [] => some []
  | v :: rest => do return (← encoding v.identifier (← v.contents)) ++ (← encodeAll rest)
end

/-- 10: the encoding of a value, if it has one. -/
def Value.encode (v : Value) : Option Bytes := do encoding v.identifier (← v.contents)

/-- 8.14.4: the implicit tag `[n]`. A value without an encoding stays as it is. -/
def Value.implicit (n : Fin 31) : Value → Value
  | sequence components | set components | constructed _ components => constructed n components
  | base => base.contents.elim base (primitive n)

/-! ## Decoding -/

/-- 1: the contents of the first encoding, after its identifier octet, and what follows them. -/
def split : Bytes → Option (Bytes × Bytes)
  | [] => none
  | l :: X =>
    if l < 0x80 then some (X.splitAt l.toNat)
    else
      let (L, X) := X.splitAt (l - 0x80).toNat
      some (X.splitAt (natOfBytesBE L))

theorem split_length {X C Y : Bytes} (h : split X = some (C, Y)) : C.length + Y.length < X.length := by
  revert h; fun_cases split X <;> simp_all <;> grind

/-- 1: the bits, the subidentifiers and the components that contents octets may stand for. -/
def readBitString : Bytes → Option Bits
  | [] => none
  | unused :: C => some ((bitsOfBytesMsb C).take (8 * C.length - unused.toNat))

def readSubidentifiers (X : Bytes) : List Nat :=
  (X.foldl (fun (done, n) x =>
    if x < 0x80 then (done ++ [128 * n + x.toNat], 0) else (done, 128 * n + (x - 0x80).toNat)) ([], 0)).1

def readOID (X : Bytes) : Option OID :=
  match readSubidentifiers X with
  | [] => none
  | n :: rest => some (min (n / 40) 2 :: (n - 40 * min (n / 40) 2) :: rest)

/-- 1: the values whose encodings, in order, `X` may be. -/
def read : (X : Bytes) → Option (List Value)
  | [] => some []
  | identifier :: X =>
    match h : split X with
    | none => none
    | some (C, rest) =>
      have := split_length h
      let v : Option Value := match identifier with
        | 0x01 => some (.boolean (C ≠ [0]))
        | 0x02 => some (.integer (BitVec.ofNat (8 * C.length) (natOfBytesBE C)).toInt)
        | 0x03 => (readBitString C).map .bitString
        | 0x04 => some (.octetString C)
        | 0x05 => some .null
        | 0x06 => (readOID C).map .oid
        | 0x30 => (read C).map .sequence
        | 0x31 => (read C).map .set
        | _ =>
          if identifier < 0x80 then
            let x := Fin.ofNat 31 identifier.toNat
            if h : _ then some (.string ⟨x, h⟩ C) else none
          else if identifier < 0xa0 then some (.primitive (.ofNat 31 (identifier - 0x80).toNat) C)
          else (read C).map (.constructed (.ofNat 31 (identifier - 0xa0).toNat))
      do return (← v) :: (← read rest)
termination_by X => X.length

/-- 1: the value whose encoding is `X`. -/
def Value.decode (X : Bytes) : Option Value := do
  let v ← (← read X).head?
  if v.encode = some X then some v else none

/-- 8.14.4: the base with this identifier octet, which has bit 6 and the contents of `v`. This undoes `implicit`. -/
def Value.retag (identifier : Byte) (v : Value) : Option Value := do
  if identifier &&& 0x20 = v.identifier &&& 0x20 then decode (← encoding identifier (← v.contents)) else none

/-! ## Types -/

/-- 1: an ASN.1 type whose values are those of `α`. `guess` has to undo `value`, and may give anything elsewhere. -/
class Syntax (α : Type) where
  value : α → Value
  guess : Value → Option α

export Syntax (value)

variable {α : Type} [Syntax α]

/-- 1: the element of `α` that `v` is the value of. -/
def ofValue (v : Value) : Option α := do
  let a ← Syntax.guess v
  if value a = v then some a else none

def encode (a : α) : Option Bytes := (value a).encode
def decode (X : Bytes) : Option α := do ofValue (← Value.decode X)

/-- 8.15: an open type. -/
instance OpenType : Syntax Value := ⟨id, some⟩

/-- 8.1.1.4: `OCTET STRING (SIZE (n))`. -/
instance SizedOctetString {n : Nat} : Syntax (Vector Byte n) where
  value x := .octetString x
  guess
    | .octetString x => if _ : n ≤ x.length then some (first n x) else none
    | _ => none

/-- 11.2.2: a bit string type with names for the bits `0` to `n - 1`. -/
structure NamedBits (n : Nat) where
  bits : Vector Bool n

/-- 3.14 and 11.2.2. -/
def removeTrailingZeros (x : Bits) : Bits := (x.reverse.dropWhile (· = 0)).reverse

instance NamedBits.syntax {n : Nat} : Syntax (NamedBits n) where
  value x := .bitString (removeTrailingZeros x.bits)
  guess
    | .bitString x => some ⟨first n (x ++ zeros n)⟩
    | _ => none

/-- 11.5: the component `[n] … DEFAULT d` of a sequence, with the value `v`. -/
def withDefault (n : Fin 31) (d v : Value) : List Value := if v = d then [] else [.tagged n v]

/-- 11.5: the value of that component. -/
def orDefault (n : Fin 31) (d : Value) : List Value → Value
  | [] => d
  | .tagged m v :: rest => if m = n then v else orDefault n d rest
  | _ :: rest => orDefault n d rest

/-- 11.6: `X` does not come after `Y`. -/
def ordered (X Y : Bytes) : Bool :=
  !greater (X ++ .replicate (Y.length - X.length) 0) (Y ++ .replicate (X.length - Y.length) 0)

/-- 11.6: a value of `SET OF`, with its components in the order of their encodings. -/
structure SetOf (α : Type) [Syntax α] where
  components : List α
  ascending : (components.filterMap encode).Pairwise (ordered · ·)

instance SetOf.syntax : Syntax (SetOf α) where
  value s := .set (s.components.map value)
  guess
    | .set l => do
      let components ← l.mapM ofValue
      if h : _ then some ⟨components, h⟩ else none
    | _ => none

end Standards.X690
