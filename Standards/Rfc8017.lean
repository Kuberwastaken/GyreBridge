import Standards.X690
import Standards.Field
import Standards.Fips180.Fast

/-!
# RFC 8017, PKCS #1: RSA Cryptography Specifications Version 2.2 (November 2016)

In the notation of section 2, `||` is `++`, `\xor` is `^^^`, `GCD` is `Nat.gcd`, `\ceil(x / y)` is `ceilDiv x y`,
`hLen` is `Hash.L` and `x^y mod n` is `powMod x y n`. An operation that stops with an error, whatever its name,
returns `none`. "Valid signature" and "consistent" are `true`. A clause stands before the first clause that
uses it, so B.2 precedes 7, and 9 precedes 8.
-/
namespace Standards.Rfc8017
open X690 Fips180

/-! ## 2 Notation -/

/-- 2: a positive integer. -/
abbrev Positive := {x : Nat // 0 < x}

instance (x : Positive) : NeZero x.val := ⟨Nat.ne_of_gt x.property⟩

/-- 2: `X` as an octet string of length `n`, which is its length. -/
def octets (n : Nat) (X : Bytes) (h : X.length = n := by bound) : Vector Byte n := ⟨X.toArray, h⟩

/-- 2: `a == b (mod n)`. -/
def Congruent (a b : Int) (n : Nat) : Prop := (n : Int) ∣ a - b

@[inherit_doc] scoped notation:50 a:51 " ≡ " b:51 " modulo " n:51 => Congruent a b n

/-- 2: `\lambda(n)`, from the prime factors of `n`. -/
def lambda (r : List Nat) : Nat := (r.map (· - 1)).foldr Nat.lcm 1

/-- 2, and 8.1.1: the length of the modulus in bits and in octets. -/
def modBits (n : Nat) : Nat := n.log2 + 1
def k (n : Nat) : Nat := ceilDiv (modBits n) 8

/-! ## 3 Key types -/

/-- 3.1. -/
structure PublicKey where
  (n e : Positive)
  deriving DecidableEq

/-- 3.1: `r` is the list of the prime factors of `n`. -/
def Factors (n : Nat) (r : List Nat) : Prop :=
  r.length ≥ 2 ∧ r.Nodup ∧ (∀ rᵢ ∈ r, IsPrime rᵢ ∧ rᵢ % 2 = 1) ∧ n = r.prod

/-- 3.1: a valid public key, with the prime factors `r`. -/
def PublicKey.Valid (P : PublicKey) (r : List Nat) : Prop :=
  Factors P.n r ∧ 3 ≤ P.e.val ∧ P.e.val ≤ P.n - 1 ∧ Nat.gcd P.e (lambda r) = 1

/-- 3.2, item 2. -/
structure Triplet where
  (r d t : Positive)
  deriving DecidableEq

structure SecondForm where
  (p q dP dQ qInv : Positive)
  triplets : List Triplet

namespace SecondForm
variable (K : SecondForm)

/-- 3.2, item 2: `u`, the factors `r_1, …, r_u`, and the components of the triplets by their index. -/
abbrev u : Nat := K.triplets.length + 2
abbrev factors : List Positive := K.p :: K.q :: K.triplets.map (·.r)
def r (i : Nat) (h : 1 ≤ i ∧ i ≤ K.u := by bound) : Positive := K.factors[i - 1]'(by bound)
def d (i : Nat) (h : 3 ≤ i ∧ i ≤ K.u := by bound) : Positive := (K.triplets[i - 3]'(by bound)).d
def t (i : Nat) (h : 3 ≤ i ∧ i ≤ K.u := by bound) : Positive := (K.triplets[i - 3]'(by bound)).t

/-- 3.2: `R_i`. -/
def R (i : Nat) (h : 3 ≤ i ∧ i ≤ K.u := by bound) : Nat :=
  ((first (i - 1) K.factors).toList.map (·.val)).prod

end SecondForm

/-- 3.2: the two representations. -/
inductive PrivateKey
  | first (n d : Positive)
  | second (K : SecondForm)

/-- 3.2: the modulus, which the second representation gives by its factors. -/
def PrivateKey.n : PrivateKey → Nat
  | first n _ => n
  | second K => (K.factors.map (·.val)).prod

/-- 3.2: a valid private key for the public key `P`, whose modulus has the prime factors `r`. -/
def PrivateKey.Valid (P : PublicKey) (r : List Nat) : PrivateKey → Prop
  | first n d => n = P.n ∧ d.val < n ∧ P.e * d ≡ 1 modulo lambda r
  | second K =>
    K.factors.map (·.val) = r ∧
    K.dP.val < K.p ∧ K.dQ.val < K.q ∧ P.e * K.dP ≡ 1 modulo K.p - 1 ∧ P.e * K.dQ ≡ 1 modulo K.q - 1 ∧
    K.qInv.val < K.p ∧ K.q * K.qInv ≡ 1 modulo K.p ∧
    ∀ i ∈ between 3 K.u,
      P.e * K.d i ≡ 1 modulo K.r i - 1 ∧ (K.t i).val < K.r i ∧ K.R i * K.t i ≡ 1 modulo K.r i

/-- 3: a key pair whose keys are valid. -/
def KeyPair (P : PublicKey) (K : PrivateKey) : Prop := ∃ r, P.Valid r ∧ K.Valid P r

/-! ## 4 Data conversion primitives -/

/-- 4.1. -/
def I2OSP (x xLen : Nat) : Option (Vector Byte xLen) :=
  -- 1.
  if h : x ≥ 256 ^ xLen then none else
  -- 2., 3.
  some (bytesBE (.ofNatLT x (by rw [Nat.pow_mul]; exact Nat.lt_of_not_ge h)))

/-- 4.2. -/
def OS2IP (X : Bytes) : Nat :=
  -- 1., 2., 3.
  natOfBytesBE X

/-! ## 5 Cryptographic primitives -/

/-- 5.1.1. -/
def RSAEP (P : PublicKey) (m : Nat) : Option Nat :=
  -- 1.
  if ¬m < P.n then none else
  -- 2.
  let c := powMod m P.e P.n
  -- 3.
  some c

/-- 5.1.2. -/
def RSADP (K : PrivateKey) (c : Nat) : Option Nat :=
  -- 1.
  if ¬c < K.n then none else
  match K with
  -- 2a., 3.
  | .first n d => some (powMod c d n)
  | .second K => Id.run do
    -- 2bi.
    let m₁ := powMod c K.dP K.p
    let m₂ := powMod c K.dQ K.q
    -- 2bii.
    let mᵢ (i : Nat) (_ : 3 ≤ i ∧ i ≤ K.u) := powMod c (K.d i) (K.r i)
    -- 2biii.
    let h := (m₁ - m₂) * K.qInv mod K.p
    -- 2biv.
    let mut m := m₂ + K.q * h.val
    -- 2bv.
    let mut R := (K.r 1).val
    for ⟨i, hi⟩ in between 3 K.u do
      -- 2bv1.
      R := R * K.r (i - 1)
      -- 2bv2.
      let h := (mᵢ i hi - m) * K.t i mod K.r i
      -- 2bv3.
      m := m + R * h.val
    -- 3.
    return some m

/-- 5.2.1. -/
def RSASP1 (K : PrivateKey) (m : Nat) : Option Nat :=
  -- 1.
  if ¬m < K.n then none else
  match K with
  -- 2a., 3.
  | .first n d => some (powMod m d n)
  | .second K => Id.run do
    -- 2b1.
    let s₁ := powMod m K.dP K.p
    let s₂ := powMod m K.dQ K.q
    -- 2b2.
    let sᵢ (i : Nat) (_ : 3 ≤ i ∧ i ≤ K.u) := powMod m (K.d i) (K.r i)
    -- 2b3.
    let h := (s₁ - s₂) * K.qInv mod K.p
    -- 2b4.
    let mut s := s₂ + K.q * h.val
    -- 2b5.
    let mut R := (K.r 1).val
    for ⟨i, hi⟩ in between 3 K.u do
      -- 2b5a.
      R := R * K.r (i - 1)
      -- 2b5b.
      let h := (sᵢ i hi - s) * K.t i mod K.r i
      -- 2b5c.
      s := s + R * h.val
    -- 3.
    return some s

/-- 5.2.2. -/
def RSAVP1 (P : PublicKey) (s : Nat) : Option Nat :=
  -- 1.
  if ¬s < P.n then none else
  -- 2.
  let m := powMod s P.e P.n
  -- 3.
  some m

/-! ## B.2 Mask generation functions -/

/-- B.2: `none` is the refusal of a length. -/
abbrev MGF := (mgfSeed : Bytes) → (maskLen : Nat) → Option (Vector Byte maskLen)

/-- B.2.1: `T` after `n` passes of the loop. -/
def MGF1.T (Hash : Hash) (mgfSeed : Bytes) (h : mgfSeed.length + 4 < Hash.max) :
    (n : Nat) → Option (Vector Byte (Hash.L * n))
  -- 2.
  | 0 => some #v[]
  -- 3.
  | counter + 1 => do
    let T ← T Hash mgfSeed h counter
    -- 3A.
    let C ← I2OSP counter 4
    -- 3B.
    return T ++ Hash (mgfSeed ++ C) (by bound)

/-- B.2.1. -/
def MGF1 (Hash : Hash) : MGF := fun mgfSeed maskLen => do
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  -- 1.
  if maskLen > 2 ^ 32 * Hash.L then none else
  if h : ¬mgfSeed.length + 4 < Hash.max then none else
  let T ← MGF1.T Hash mgfSeed (by omega) (ceilDiv maskLen Hash.L)
  -- 4.
  return first maskLen T (by simpa [Nat.mul_comm] using le_ceilDiv_mul maskLen Hash.L)

/-! ## 7 Encryption schemes -/

/-- 7.1.1. -/
def RSAES_OAEP_ENCRYPT (Hash : Hash) (MGF : MGF) (P : PublicKey) (M : Bytes) (L : Bytes := [])
    (seed : RBG Hash.L) : Option (Vector Byte (k P.n)) := do
  let k := k P.n
  let hLen := Hash.L
  let mLen := M.length
  -- 1a.
  if hL : ¬L.length < Hash.max then none else
  -- 1b.
  if hM : (mLen : Int) > k - 2 * hLen - 2 then none else
  -- 2a.
  let lHash := Hash L (by omega)
  -- 2b.
  let PS : Bytes := .replicate (k - mLen - 2 * hLen - 2) 0x00
  -- 2c.
  let DB := octets (k - hLen - 1) (lHash.toList ++ PS ++ [0x01] ++ M)
  -- 2d.
  let seed ← seed
  -- 2e.
  let dbMask ← MGF seed (k - hLen - 1)
  -- 2f.
  let maskedDB := DB ^^^ dbMask
  -- 2g.
  let seedMask ← MGF maskedDB hLen
  -- 2h.
  let maskedSeed := seed ^^^ seedMask
  -- 2i.
  let EM := octets k ([0x00] ++ maskedSeed.toList ++ maskedDB.toList)
  -- 3a.
  let m := OS2IP EM
  -- 3b.
  let c ← RSAEP P m
  -- 3c.
  let C ← I2OSP c k
  -- 4.
  return C

/-- 7.1.2. -/
def RSAES_OAEP_DECRYPT (Hash : Hash) (MGF : MGF) (K : PrivateKey) (C : Bytes) (L : Bytes := []) :
    Option Bytes := do
  let k := k K.n
  let hLen := Hash.L
  -- 1a.
  if hL : ¬L.length < Hash.max then none else
  -- 1b.
  if C.length ≠ k then none else
  -- 1c.
  if hk : k < 2 * hLen + 2 then none else
  -- 2a.
  let c := OS2IP C
  -- 2b.
  let m ← RSADP K c
  -- 2c.
  let EM ← I2OSP m k
  -- 3a.
  let lHash := Hash L (by omega)
  -- 3b.
  let Y := EM[0]
  let maskedSeed := first hLen (EM.toList.drop 1)
  let maskedDB := octets (k - hLen - 1) (EM.toList.drop (1 + hLen))
  -- 3c.
  let seedMask ← MGF maskedDB hLen
  -- 3d.
  let seed := maskedSeed ^^^ seedMask
  -- 3e.
  let dbMask ← MGF seed (k - hLen - 1)
  -- 3f.
  let DB := maskedDB ^^^ dbMask
  -- 3g.
  let lHash' := first hLen DB.toList
  let 0x01 :: M := (DB.toList.drop hLen).dropWhile (· = 0x00) | none
  if lHash ≠ lHash' ∨ Y ≠ 0x00 then none else
  -- 4.
  return M

/-- 7.2.1. -/
def RSAES_PKCS1_V1_5_ENCRYPT (P : PublicKey) (M : Bytes) (PS : RBG (k P.n - M.length - 3))
    (_h : ∀ X ∈ PS, 0x00 ∉ X := by bound) : Option (Vector Byte (k P.n)) := do
  let k := k P.n
  let mLen := M.length
  -- 1.
  if hM : (mLen : Int) > k - 11 then none else
  -- 2a.
  let PS ← PS
  -- 2b.
  let EM := octets k ([0x00, 0x02] ++ PS.toList ++ [0x00] ++ M)
  -- 3a.
  let m := OS2IP EM
  -- 3b.
  let c ← RSAEP P m
  -- 3c.
  let C ← I2OSP c k
  -- 4.
  return C

/-- 7.2.2. -/
def RSAES_PKCS1_V1_5_DECRYPT (K : PrivateKey) (C : Bytes) : Option Bytes := do
  let k := k K.n
  -- 1.
  if h : C.length ≠ k ∨ k < 11 then none else
  -- 2a.
  let c := OS2IP C
  -- 2b.
  let m ← RSADP K c
  -- 2c.
  let EM ← I2OSP m k
  -- 3.
  let (PS, _ :: M) := (EM.toList.drop 2).span (· ≠ 0x00) | none
  if EM[0] ≠ 0x00 ∨ EM[1] ≠ 0x02 ∨ PS.length < 8 then none else
  -- 4.
  return M

/-! ## 9 Encoding methods for signatures with appendix -/

/-- 9.1.1, step 11, and 9.1.2, step 9: `X` with the leftmost `b` bits of its leftmost octet set to zero. -/
def clearLeft {n : Nat} (b : Nat) (X : Vector Byte n) (h : 0 < n := by bound) : Vector Byte n :=
  X.set 0 (X[0] &&& (0xff : Byte) >>> b)

/-- 9.1.1. -/
def EMSA_PSS_ENCODE (Hash : Hash) (MGF : MGF) (sLen : Nat) (M : Bytes) (emBits : Nat) (salt : RBG sLen)
    (h : 8 + Hash.L + sLen < Hash.max := by bound) : Option (Vector Byte (ceilDiv emBits 8)) := do
  let emLen := ceilDiv emBits 8
  let hLen := Hash.L
  -- 1.
  if hM : ¬M.length < Hash.max then none else
  -- 2.
  let mHash := Hash M (by omega)
  -- 3.
  if hem : emLen < hLen + sLen + 2 then none else
  -- 4.
  let salt ← salt
  -- 5.
  let M' := octets (8 + hLen + sLen)
    ([0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++ mHash.toList ++ salt.toList)
  -- 6.
  let H := Hash M' (by bound)
  -- 7.
  let PS : Bytes := .replicate (emLen - sLen - hLen - 2) 0x00
  -- 8.
  let DB := octets (emLen - hLen - 1) (PS ++ [0x01] ++ salt.toList)
  -- 9.
  let dbMask ← MGF H (emLen - hLen - 1)
  -- 10.
  let maskedDB := DB ^^^ dbMask
  -- 11.
  let maskedDB := clearLeft (8 * emLen - emBits) maskedDB
  -- 12.
  let EM := octets emLen (maskedDB.toList ++ H.toList ++ [0xbc])
  -- 13.
  return EM

/-- 9.1.2. -/
def EMSA_PSS_VERIFY (Hash : Hash) (MGF : MGF) (sLen : Nat) (M : Bytes) (emBits : Nat)
    (EM : Vector Byte (ceilDiv emBits 8)) (h : 8 + Hash.L + sLen < Hash.max := by bound) : Bool := Id.run do
  let emLen := ceilDiv emBits 8
  let hLen := Hash.L
  -- 1.
  if hM : ¬M.length < Hash.max then false else
  -- 2.
  let mHash := Hash M (by omega)
  -- 3.
  if hem : emLen < hLen + sLen + 2 then false else
  -- 4.
  if EM[emLen - 1] ≠ 0xbc then false else
  -- 5.
  let maskedDB := first (emLen - hLen - 1) EM.toList
  let H := first hLen (EM.toList.drop (emLen - hLen - 1))
  -- 6.
  if first (8 * emLen - emBits) (bitsMsb maskedDB[0]).toList (by simp [emLen, ceilDiv]; omega) ≠ zeros _
  then false else
  -- 7.
  let some dbMask := MGF H (emLen - hLen - 1) | false
  -- 8.
  let DB := maskedDB ^^^ dbMask
  -- 9.
  let DB := clearLeft (8 * emLen - emBits) DB
  -- 10.
  if first (emLen - hLen - sLen - 2) DB.toList ≠ .replicate _ 0x00 ∨ DB[emLen - hLen - sLen - 1 - 1] ≠ 0x01
  then false else
  -- 11.
  let salt := octets sLen (DB.toList.drop (emLen - hLen - 1 - sLen))
  -- 12.
  let M' := octets (8 + hLen + sLen)
    ([0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++ mHash.toList ++ salt.toList)
  -- 13.
  let H' := Hash M' (by bound)
  -- 14.
  return H = H'

/-- C. -/
structure AlgorithmIdentifier where
  algorithm : OID
  parameters : Option Value
  deriving DecidableEq

instance AlgorithmIdentifier.syntax : Syntax AlgorithmIdentifier where
  value a := .sequence (.oid a.algorithm :: a.parameters.toList)
  guess
    | .sequence (.oid algorithm :: parameters) => some ⟨algorithm, parameters.head?⟩
    | _ => none

/-- A.2.4. -/
structure DigestInfo where
  digestAlgorithm : AlgorithmIdentifier
  digest : Bytes

instance DigestInfo.syntax : Syntax DigestInfo where
  value D := .sequence [value D.digestAlgorithm, .octetString D.digest]
  guess
    | .sequence [a, .octetString digest] => do return ⟨← ofValue a, digest⟩
    | _ => none

/-- 9.2: `id` is the object identifier of `Hash`, and B.1 gives the parameters. -/
def EMSA_PKCS1_v1_5_ENCODE (Hash : Hash) (id : OID) (M : Bytes) (emLen : Nat) : Option (Vector Byte emLen) := do
  -- 1.
  if hM : ¬M.length < Hash.max then none else
  let H := Hash M (by omega)
  -- 2.
  let T ← encode (DigestInfo.mk ⟨id, some .null⟩ H)
  let tLen := T.length
  -- 3.
  if hem : emLen < tLen + 11 then none else
  -- 4.
  let PS : Bytes := .replicate (emLen - tLen - 3) 0xff
  -- 5.
  let EM := octets emLen ([0x00, 0x01] ++ PS ++ [0x00] ++ T)
  -- 6.
  return EM

/-! ## 8 Signature schemes with appendix -/

/-- 8.1.1. -/
def RSASSA_PSS_SIGN (Hash : Hash) (MGF : MGF) (sLen : Nat) (K : PrivateKey) (M : Bytes) (salt : RBG sLen)
    (h : 8 + Hash.L + sLen < Hash.max := by bound) : Option (Vector Byte (k K.n)) := do
  -- 1.
  let EM ← EMSA_PSS_ENCODE Hash MGF sLen M (modBits K.n - 1) salt
  -- 2a.
  let m := OS2IP EM
  -- 2b.
  let s ← RSASP1 K m
  -- 2c.
  let S ← I2OSP s (k K.n)
  -- 3.
  return S

/-- 8.1.2. -/
def RSASSA_PSS_VERIFY (Hash : Hash) (MGF : MGF) (sLen : Nat) (P : PublicKey) (M S : Bytes)
    (h : 8 + Hash.L + sLen < Hash.max := by bound) : Bool := Id.run do
  -- 1.
  if S.length ≠ k P.n then false else
  -- 2a.
  let s := OS2IP S
  -- 2b.
  let some m := RSAVP1 P s | false
  -- 2c.
  let emLen := ceilDiv (modBits P.n - 1) 8
  let some EM := I2OSP m emLen | false
  -- 3.
  let Result := EMSA_PSS_VERIFY Hash MGF sLen M (modBits P.n - 1) EM
  -- 4.
  return Result

/-- 8.2.1. -/
def RSASSA_PKCS1_V1_5_SIGN (Hash : Hash) (id : OID) (K : PrivateKey) (M : Bytes) :
    Option (Vector Byte (k K.n)) := do
  -- 1.
  let EM ← EMSA_PKCS1_v1_5_ENCODE Hash id M (k K.n)
  -- 2a.
  let m := OS2IP EM
  -- 2b.
  let s ← RSASP1 K m
  -- 2c.
  let S ← I2OSP s (k K.n)
  -- 3.
  return S

/-- 8.2.2: `none` is an error, and `some false` is "invalid signature". -/
def RSASSA_PKCS1_V1_5_VERIFY (Hash : Hash) (id : OID) (P : PublicKey) (M S : Bytes) : Option Bool := do
  -- 1.
  if S.length ≠ k P.n then return false
  -- 2a.
  let s := OS2IP S
  -- 2b.
  let some m := RSAVP1 P s | return false
  -- 2c.
  let some EM := I2OSP m (k P.n) | return false
  -- 3.
  let EM' ← EMSA_PKCS1_v1_5_ENCODE Hash id M (k P.n)
  -- 4.
  return EM = EM'

/-! ## A.1 RSA key representation -/

/-- C. -/
def pkcs_1 : OID := [1, 2, 840, 113549, 1, 1]

/-- A.1. -/
def rsaEncryption : OID := pkcs_1 ++ [1]
def rsaEncryption.identifier : AlgorithmIdentifier := ⟨rsaEncryption, some .null⟩

/-- A.1: a positive integer as an INTEGER. -/
instance Positive.syntax : Syntax Positive where
  value x := .integer x
  guess
    | .integer (.ofNat (x + 1)) => some ⟨x + 1, by omega⟩
    | _ => none

/-- A.1.1. -/
instance RSAPublicKey : Syntax PublicKey where
  value P := .sequence [value P.n, value P.e]
  guess
    | .sequence [n, e] => do return ⟨← ofValue n, ← ofValue e⟩
    | _ => none

/-- A.1.2. -/
instance OtherPrimeInfo : Syntax Triplet where
  value T := .sequence [value T.r, value T.d, value T.t]
  guess
    | .sequence [r, d, t] => do return ⟨← ofValue r, ← ofValue d, ← ofValue t⟩
    | _ => none

/-- A.1.2: `otherPrimeInfos` is omitted if the list is empty, and that decides the version. -/
structure RSAPrivateKey where
  (modulus publicExponent privateExponent prime1 prime2 exponent1 exponent2 coefficient : Positive)
  otherPrimeInfos : List Triplet

namespace RSAPrivateKey
variable (K : RSAPrivateKey)

def version : Int := if K.otherPrimeInfos = [] then 0 else 1

instance «syntax» : Syntax RSAPrivateKey where
  value K := .sequence ([.integer K.version, value K.modulus, value K.publicExponent, value K.privateExponent,
      value K.prime1, value K.prime2, value K.exponent1, value K.exponent2, value K.coefficient] ++
    if K.otherPrimeInfos = [] then [] else [.sequence (K.otherPrimeInfos.map value)])
  guess
    | .sequence (_ :: n :: e :: d :: p :: q :: dP :: dQ :: qInv :: others) => do
      let others ← if let [.sequence l] := others then l.mapM ofValue else some []
      return ⟨← ofValue n, ← ofValue e, ← ofValue d, ← ofValue p, ← ofValue q, ← ofValue dP, ← ofValue dQ,
        ← ofValue qInv, others⟩
    | _ => none

/-- A.1.2: the keys of section 3 that the fields give. -/
def publicKey : PublicKey := ⟨K.modulus, K.publicExponent⟩
def firstForm : PrivateKey := .first K.modulus K.privateExponent
def secondForm : SecondForm := ⟨K.prime1, K.prime2, K.exponent1, K.exponent2, K.coefficient, K.otherPrimeInfos⟩

/-- A.1.2: the fields have their meanings. -/
def Valid : Prop :=
  let S := K.secondForm
  let r := S.factors.map (·.val)
  let d := K.privateExponent.val
  K.publicKey.Valid r ∧ K.firstForm.Valid K.publicKey r ∧
  S.dP = d % (S.p - 1) ∧ S.dQ = d % (S.q - 1) ∧ S.qInv.val < S.p ∧ S.q * S.qInv ≡ 1 modulo S.p ∧
  ∀ i ∈ between 3 S.u, S.d i = d % (S.r i - 1) ∧ (S.t i).val < S.r i ∧ S.R i * S.t i ≡ 1 modulo S.r i

end RSAPrivateKey

/-! ## B.1 Hash functions -/

/-- B.1. -/
def id_md2 : OID := [1, 2, 840, 113549, 2, 2]
def id_md5 : OID := [1, 2, 840, 113549, 2, 5]
def id_sha1 : OID := [1, 3, 14, 3, 2, 26]
def id_sha224 : OID := [2, 16, 840, 1, 101, 3, 4, 2, 4]
def id_sha256 : OID := [2, 16, 840, 1, 101, 3, 4, 2, 1]
def id_sha384 : OID := [2, 16, 840, 1, 101, 3, 4, 2, 2]
def id_sha512 : OID := [2, 16, 840, 1, 101, 3, 4, 2, 3]
def id_sha512_224 : OID := [2, 16, 840, 1, 101, 3, 4, 2, 5]
def id_sha512_256 : OID := [2, 16, 840, 1, 101, 3, 4, 2, 6]

/-! ## A.2 Scheme identification

An identifier in one of the sets of algorithms is given its meaning by a function, which refuses the others. -/

/-- A.2.1, with the functions that B.1 assigns to the identifiers. -/
def OAEP_PSSDigestAlgorithms : List (OID × Hash) := [
  (id_sha1, SHA1.bytes), (id_sha224, SHA224.bytes), (id_sha256, SHA256.bytes), (id_sha384, SHA384.bytes),
  (id_sha512, SHA512.bytes), (id_sha512_224, SHA512_224.bytes), (id_sha512_256, SHA512_256.bytes)]

/-- A.2.1: the hash function that a `HashAlgorithm` identifies. B.1 allows two forms of the parameters. -/
def HashAlgorithm (a : AlgorithmIdentifier) : Option Hash :=
  if a.parameters = none ∨ a.parameters = some .null then OAEP_PSSDigestAlgorithms.lookup a.algorithm else none

def sha1 : AlgorithmIdentifier := ⟨id_sha1, some .null⟩

/-- B.2.1. -/
def id_mgf1 : OID := pkcs_1 ++ [8]

/-- A.2.1: the function that a `MaskGenAlgorithm` identifies. -/
def MaskGenAlgorithm (a : AlgorithmIdentifier) : Option MGF := do
  if a.algorithm ≠ id_mgf1 then none else
  return MGF1 (← HashAlgorithm (← ofValue (← a.parameters)))

def mgf1SHA1 : AlgorithmIdentifier := ⟨id_mgf1, some (value sha1)⟩

def id_pSpecified : OID := pkcs_1 ++ [9]

/-- A.2.1: the label that a `PSourceAlgorithm` holds. -/
def PSourceAlgorithm (a : AlgorithmIdentifier) : Option Bytes := do
  if a.algorithm ≠ id_pSpecified then none else
  let some (.octetString L) := a.parameters | none
  return L

def emptyString : Bytes := []
def pSpecifiedEmpty : AlgorithmIdentifier := ⟨id_pSpecified, some (.octetString emptyString)⟩

/-- A.2.1. -/
def id_RSAES_OAEP : OID := pkcs_1 ++ [7]

structure RSAES_OAEP_params where
  hashAlgorithm : AlgorithmIdentifier := sha1
  maskGenAlgorithm : AlgorithmIdentifier := mgf1SHA1
  pSourceAlgorithm : AlgorithmIdentifier := pSpecifiedEmpty

instance RSAES_OAEP_params.syntax : Syntax RSAES_OAEP_params where
  value p := .sequence (withDefault 0 (value sha1) (value p.hashAlgorithm) ++
    withDefault 1 (value mgf1SHA1) (value p.maskGenAlgorithm) ++
    withDefault 2 (value pSpecifiedEmpty) (value p.pSourceAlgorithm))
  guess
    | .sequence l => do
      return ⟨← ofValue (orDefault 0 (value sha1) l), ← ofValue (orDefault 1 (value mgf1SHA1) l),
        ← ofValue (orDefault 2 (value pSpecifiedEmpty) l)⟩
    | _ => none

/-- A.2.1: `Hash`, `MGF` and `L`. -/
def RSAES_OAEP_params.options (p : RSAES_OAEP_params) : Option (Hash × MGF × Bytes) := do
  return (← HashAlgorithm p.hashAlgorithm, ← MaskGenAlgorithm p.maskGenAlgorithm,
    ← PSourceAlgorithm p.pSourceAlgorithm)

def rSAES_OAEP_Default_Identifier : AlgorithmIdentifier := ⟨id_RSAES_OAEP, some (value (α := RSAES_OAEP_params) {
  hashAlgorithm := sha1, maskGenAlgorithm := mgf1SHA1, pSourceAlgorithm := pSpecifiedEmpty})⟩

/-- A.2.3. -/
def id_RSASSA_PSS : OID := pkcs_1 ++ [10]
def trailerFieldBC : Int := 1

structure RSASSA_PSS_params where
  hashAlgorithm : AlgorithmIdentifier := sha1
  maskGenAlgorithm : AlgorithmIdentifier := mgf1SHA1
  saltLength : Int := 20
  trailerField : Int := trailerFieldBC

instance RSASSA_PSS_params.syntax : Syntax RSASSA_PSS_params where
  value p := .sequence (withDefault 0 (value sha1) (value p.hashAlgorithm) ++
    withDefault 1 (value mgf1SHA1) (value p.maskGenAlgorithm) ++
    withDefault 2 (.integer 20) (.integer p.saltLength) ++
    withDefault 3 (.integer trailerFieldBC) (.integer p.trailerField))
  guess
    | .sequence l => do
      let .integer saltLength := orDefault 2 (.integer 20) l | none
      let .integer trailerField := orDefault 3 (.integer trailerFieldBC) l | none
      return ⟨← ofValue (orDefault 0 (value sha1) l), ← ofValue (orDefault 1 (value mgf1SHA1) l),
        saltLength, trailerField⟩
    | _ => none

/-- A.2.3: `Hash`, `MGF` and `sLen`. -/
def RSASSA_PSS_params.options (p : RSASSA_PSS_params) : Option (Hash × MGF × Nat) := do
  let .ofNat sLen := p.saltLength | none
  if p.trailerField ≠ 1 then none else
  return (← HashAlgorithm p.hashAlgorithm, ← MaskGenAlgorithm p.maskGenAlgorithm, sLen)

def rSASSA_PSS_Default_Identifier : AlgorithmIdentifier := ⟨id_RSASSA_PSS, some (value (α := RSASSA_PSS_params) {
  hashAlgorithm := sha1, maskGenAlgorithm := mgf1SHA1, saltLength := 20, trailerField := trailerFieldBC})⟩

/-- A.2.4. -/
def md2WithRSAEncryption : OID := pkcs_1 ++ [2]
def md5WithRSAEncryption : OID := pkcs_1 ++ [4]
def sha1WithRSAEncryption : OID := pkcs_1 ++ [5]
def sha224WithRSAEncryption : OID := pkcs_1 ++ [14]
def sha256WithRSAEncryption : OID := pkcs_1 ++ [11]
def sha384WithRSAEncryption : OID := pkcs_1 ++ [12]
def sha512WithRSAEncryption : OID := pkcs_1 ++ [13]
def sha512_224WithRSAEncryption : OID := pkcs_1 ++ [15]
def sha512_256WithRSAEncryption : OID := pkcs_1 ++ [16]

/-- A.2.4: the set, each member with the identifier of the signature scheme that the table assigns to it. -/
def PKCS1_v1_5DigestAlgorithms : List (OID × OID) := [
  (id_md2, md2WithRSAEncryption), (id_md5, md5WithRSAEncryption), (id_sha1, sha1WithRSAEncryption),
  (id_sha224, sha224WithRSAEncryption), (id_sha256, sha256WithRSAEncryption),
  (id_sha384, sha384WithRSAEncryption), (id_sha512, sha512WithRSAEncryption),
  (id_sha512_224, sha512_224WithRSAEncryption), (id_sha512_256, sha512_256WithRSAEncryption)]

/-- A.2.4: whether the identifier is a `DigestAlgorithm`, with the parameters that B.1 allows. -/
def DigestAlgorithm (a : AlgorithmIdentifier) : Bool :=
  a.algorithm ∈ PKCS1_v1_5DigestAlgorithms.map (·.1) ∧
  (a.parameters = some .null ∨ a.parameters = none ∧ a.algorithm ∉ [id_md2, id_md5])

/-- A.2: whether the identifier is in the set and has parameters that A.2.1 to A.2.4 allow. -/
def PKCS1Algorithms (a : AlgorithmIdentifier) : Bool :=
  if a.algorithm ∈ rsaEncryption :: PKCS1_v1_5DigestAlgorithms.map (·.2) then a.parameters = some .null
  else if a.algorithm = id_RSAES_OAEP then (a.parameters.bind ofValue >>= RSAES_OAEP_params.options).isSome
  else if a.algorithm = id_RSASSA_PSS then (a.parameters.bind ofValue >>= RSASSA_PSS_params.options).isSome
  else (PSourceAlgorithm a).isSome

end Standards.Rfc8017
