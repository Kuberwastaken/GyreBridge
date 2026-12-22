import Standards.Rfc8017

/-!
# The structures of PKIX that carry keys and signatures

RFC 5480, 8410, 9881, 9909 and 9935 repeat these types from RFC 5280, 5911, 5912 and 5958, or import them. A hyphen in
a name is written as an underscore. `AlgorithmIdentifier` is in `Standards.Rfc8017`.
-/
namespace Standards.Pkix
open X690
open Rfc8017 (AlgorithmIdentifier)

/-- The `n` octets that a bit string holds, with the most significant bit first. `bitsOfBytesMsb` is the reverse. -/
def octets (n : Nat) (x : Bits) : Option (Vector Byte n) :=
  if h : x.length = 8 * n then some (bytesOfBitsMsb (first (8 * n) x)) else none

/-! ## RFC 5280 -/

/-- RFC 5280, 4.1. -/
structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  subjectPublicKey : Bits

instance SubjectPublicKeyInfo.syntax : Syntax SubjectPublicKeyInfo where
  value I := .sequence [value I.algorithm, .bitString I.subjectPublicKey]
  guess
    | .sequence [algorithm, .bitString subjectPublicKey] => do return ⟨← ofValue algorithm, subjectPublicKey⟩
    | _ => none

/-- RFC 5280, 4.2.1.3. -/
abbrev KeyUsage := NamedBits 9

def digitalSignature : Fin 9 := 0
def nonRepudiation : Fin 9 := 1
def keyEncipherment : Fin 9 := 2
def dataEncipherment : Fin 9 := 3
def keyAgreement : Fin 9 := 4
def keyCertSign : Fin 9 := 5
def cRLSign : Fin 9 := 6
def encipherOnly : Fin 9 := 7
def decipherOnly : Fin 9 := 8

namespace KeyUsage
variable (u : KeyUsage)

/-- RFC 5280, 4.2.1.3: the bit is set, at least one of the bits is set, none of them is set, and no other bit is set. -/
def has (b : Fin 9) : Bool := u.bits[b]
def hasSome (l : List (Fin 9)) : Bool := ∃ b ∈ l, has u b
def hasNone (l : List (Fin 9)) : Bool := ∀ b ∈ l, ¬has u b
def hasOnly (l : List (Fin 9)) : Bool := ∀ b, has u b → b ∈ l

/-- RFC 5280, 4.2.1.3: the requirements on the bits, where `cA` is the bit in the basic constraints. -/
def conforms (cA : Bool) : Bool := (has u keyCertSign → cA) ∧ ∃ b, has u b

end KeyUsage

/-! ## RFC 5912 -/

/-- RFC 5912, 14: the type of certificates and revocation lists. What is signed is left open. -/
structure SIGNED where
  toBeSigned : Value
  algorithmIdentifier : AlgorithmIdentifier
  signature : Bits

instance SIGNED.syntax : Syntax SIGNED where
  value S := .sequence [S.toBeSigned, value S.algorithmIdentifier, .bitString S.signature]
  guess
    | .sequence [toBeSigned, algorithmIdentifier, .bitString signature] => do
      return ⟨toBeSigned, ← ofValue algorithmIdentifier, signature⟩
    | _ => none

/-- RFC 5912, 3: the identifier of an algorithm whose parameters are absent. -/
def absent (id : OID) : AlgorithmIdentifier := ⟨id, none⟩

/-- RFC 5912, 3: objects of the classes, for algorithms whose parameters are absent. -/
structure PUBLIC_KEY where
  id : OID
  keyUsage : List (Fin 9)

structure SIGNATURE_ALGORITHM where
  id : OID
  PublicKeySet : List PUBLIC_KEY

structure KEY_AGREE where
  id : OID
  PublicKeySet : List PUBLIC_KEY

/-- The identifier `signature` names a member of the set, and this member takes keys of the algorithm `key`. -/
def takes (set : List SIGNATURE_ALGORITHM) (signature key : AlgorithmIdentifier) : Bool :=
  ∃ sa ∈ set, signature = absent sa.id ∧ ∃ pk ∈ sa.PublicKeySet, key = absent pk.id

/-! ## RFC 5958 -/

/-- RFC 5911, 6. -/
structure Attribute where
  attrType : OID
  attrValues : SetOf Value

instance Attribute.syntax : Syntax Attribute where
  value a := .sequence [.oid a.attrType, value a.attrValues]
  guess
    | .sequence [.oid attrType, attrValues] => do return ⟨attrType, ← ofValue attrValues⟩
    | _ => none

/-- RFC 5958, 2. -/
abbrev Attributes := SetOf Attribute

structure OneAsymmetricKey where
  privateKeyAlgorithm : AlgorithmIdentifier
  privateKey : Bytes
  attributes : Option Attributes
  publicKey : Option Bits

def OneAsymmetricKey.version (K : OneAsymmetricKey) : Int := if K.publicKey.isSome then 1 else 0

instance OneAsymmetricKey.syntax : Syntax OneAsymmetricKey where
  value K := .sequence ([.integer K.version, value K.privateKeyAlgorithm, .octetString K.privateKey] ++
    (K.attributes.map fun a => (value a).implicit 0).toList ++
    (K.publicKey.map fun x => (Value.bitString x).implicit 1).toList)
  guess
    | .sequence (_ :: algorithm :: .octetString privateKey :: rest) => do
      return ⟨← ofValue algorithm, privateKey,
        rest.findSome? fun | .constructed _ l => ofValue (.set l) | _ => none,
        rest.findSome? fun | .primitive _ C => readBitString C | _ => none⟩
    | _ => none

/-! ## Keys without ASN.1 wrapping -/

/-- A set of algorithms whose parameters are absent and whose public keys are strings of `size` octets, with the
contents of the field `privateKey`. -/
class KeyFormat (A : Type) where
  set : List A
  pk : A → PUBLIC_KEY
  size : A → Nat
  PrivateKey : A → Type
  write {a : A} : PrivateKey a → Option Bytes
  read (a : A) : Bytes → Option (PrivateKey a)

open KeyFormat
variable (A : Type) [KeyFormat A]

/-- The member of the set that the identifier names. -/
def identify (algorithm : AlgorithmIdentifier) : Option A := set.find? fun a => algorithm = absent (pk a).id

structure PublicKey where
  algorithm : A
  key : Vector Byte (size algorithm)

/-- What a `OneAsymmetricKey` holds. -/
structure KeyPackage where
  algorithm : A
  privateKey : PrivateKey algorithm
  attributes : Option Attributes := none
  publicKey : Option (Vector Byte (size algorithm)) := none

def SubjectPublicKeyInfo.publicKey (I : SubjectPublicKeyInfo) : Option (PublicKey A) := do
  let a ← identify A I.algorithm
  return ⟨a, ← octets _ I.subjectPublicKey⟩

def OneAsymmetricKey.keyPackage (K : OneAsymmetricKey) : Option (KeyPackage A) := do
  let a ← identify A K.privateKeyAlgorithm
  return ⟨a, ← read a K.privateKey, K.attributes, ← K.publicKey.mapM (octets _)⟩

variable {A}

def PublicKey.subjectPublicKeyInfo (P : PublicKey A) : SubjectPublicKeyInfo :=
  ⟨absent (pk P.algorithm).id, bitsOfBytesMsb P.key⟩

def KeyPackage.identifier (K : KeyPackage A) : AlgorithmIdentifier := absent (pk K.algorithm).id

def KeyPackage.oneAsymmetricKey (K : KeyPackage A) : Option OneAsymmetricKey := do
  return ⟨K.identifier, ← write K.privateKey, K.attributes, K.publicKey.map (bitsOfBytesMsb ·)⟩

/-- RFC 9881, 6, and RFC 9935, 6: the three forms of a private key, with a seed of `s` octets and an expanded key of
`n` octets. -/
inductive SeedOrExpanded (s n : Nat)
  | seed (seed : Vector Byte s)
  | expandedKey (expandedKey : Vector Byte n)
  | both (seed : Vector Byte s) (expandedKey : Vector Byte n)

instance SeedOrExpanded.syntax {s n : Nat} : Syntax (SeedOrExpanded s n) where
  value
    | .seed x => (value x).implicit 0
    | .expandedKey y => value y
    | .both x y => .sequence [value x, value y]
  guess
    | .primitive _ C => .seed <$> ofValue (.octetString C)
    | .sequence [x, y] => do return .both (← ofValue x) (← ofValue y)
    | y => .expandedKey <$> ofValue y

/-- RFC 9881, 6, and RFC 9935, 6: the seed-only format. -/
def SeedOrExpanded.RecommendedFormat {s n : Nat} : SeedOrExpanded s n → Bool
  | seed _ => true
  | expandedKey _ | both .. => false

/-- RFC 9881, 8.1, and RFC 9935, 7: what is exported has the seed. -/
def SeedOrExpanded.RecommendedExport {s n : Nat} : SeedOrExpanded s n → Bool
  | seed _ | both .. => true
  | expandedKey _ => false

end Standards.Pkix
