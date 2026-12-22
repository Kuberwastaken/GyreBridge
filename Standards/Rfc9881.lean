import Standards.Fips204.Fast
import Standards.Pkix

/-!
# RFC 9881, Algorithm Identifiers for the Module-Lattice-Based Digital Signature Algorithm (ML-DSA) (October 2025)

The types that the text repeats from RFC 5912 and RFC 5958 are in `Standards.Pkix`, and so are the functions that read
and write keys in a `KeyFormat`. Section 4 stands before 3, which uses it. A hyphen in a name is written as an
underscore, and a rejection or an error is `none` or `false`.
-/
namespace Standards.Rfc9881
open X690 Pkix
open Fips204 hiding PublicKey

/-- Table 1. -/
def id_mod_x509_ml_dsa_2025 : OID := [1, 3, 6, 1, 5, 5, 7, 0, 119]

/-- A. -/
def nistAlgorithms : OID := [2, 16, 840, 1, 101, 3, 4]
def sigAlgs : OID := nistAlgorithms ++ [3]

/-- 2. -/
def id_ml_dsa_44 : OID := sigAlgs ++ [17]
def id_ml_dsa_65 : OID := sigAlgs ++ [18]
def id_ml_dsa_87 : OID := sigAlgs ++ [19]

/-- 2: the values of `*`. -/
inductive Algorithm | ml_dsa_44 | ml_dsa_65 | ml_dsa_87

@[reducible] def Algorithm.parameters : Algorithm → ParameterSet
  | ml_dsa_44 => ML_DSA_44
  | ml_dsa_65 => ML_DSA_65
  | ml_dsa_87 => ML_DSA_87

/-- 4. -/
def pk_ml_dsa_44 : PUBLIC_KEY := ⟨id_ml_dsa_44, [digitalSignature, nonRepudiation, keyCertSign, cRLSign]⟩
def pk_ml_dsa_65 : PUBLIC_KEY := ⟨id_ml_dsa_65, [digitalSignature, nonRepudiation, keyCertSign, cRLSign]⟩
def pk_ml_dsa_87 : PUBLIC_KEY := ⟨id_ml_dsa_87, [digitalSignature, nonRepudiation, keyCertSign, cRLSign]⟩

abbrev ML_DSA_44_PublicKey := Vector Byte 1312
abbrev ML_DSA_65_PublicKey := Vector Byte 1952
abbrev ML_DSA_87_PublicKey := Vector Byte 2592

/-- 3. -/
def sa_ml_dsa_44 : SIGNATURE_ALGORITHM := ⟨id_ml_dsa_44, [pk_ml_dsa_44]⟩
def sa_ml_dsa_65 : SIGNATURE_ALGORITHM := ⟨id_ml_dsa_65, [pk_ml_dsa_65]⟩
def sa_ml_dsa_87 : SIGNATURE_ALGORITHM := ⟨id_ml_dsa_87, [pk_ml_dsa_87]⟩

/-- A. -/
def SignatureAlgorithms : List SIGNATURE_ALGORITHM := [sa_ml_dsa_44, sa_ml_dsa_65, sa_ml_dsa_87]

/-- 5. -/
def keyUsage (cA : Bool) (u : KeyUsage) : Bool :=
  u.hasSome [digitalSignature, nonRepudiation, keyCertSign, cRLSign] ∧
  u.hasNone [keyEncipherment, dataEncipherment, keyAgreement, encipherOnly, decipherOnly] ∧
  u.conforms cA

/-- 6. -/
abbrev ML_DSA_44_PrivateKey := SeedOrExpanded 32 2560
abbrev ML_DSA_65_PrivateKey := SeedOrExpanded 32 4032
abbrev ML_DSA_87_PrivateKey := SeedOrExpanded 32 4896

/-- 6: the same type for any parameter set, with the size in FIPS 204. -/
abbrev ML_DSA_PrivateKey [ParameterSet] := SeedOrExpanded 32 (32 + 32 + 64 + 32 * ((ℓ + k) * bitlen (2 * η) + d * k))

/-- 4 and 6. -/
instance keyFormat : KeyFormat Algorithm where
  set := [.ml_dsa_44, .ml_dsa_65, .ml_dsa_87]
  pk | .ml_dsa_44 => pk_ml_dsa_44 | .ml_dsa_65 => pk_ml_dsa_65 | .ml_dsa_87 => pk_ml_dsa_87
  size a := let _ := a.parameters; 32 + 32 * k * (bitlen (q - 1) - d)
  PrivateKey a := @ML_DSA_PrivateKey a.parameters
  write := encode
  read _ := decode

section
variable [ParameterSet]

/-- 8.1: Algorithm 1 of FIPS 204, with the seed in the output. -/
def KeyGen
    -- 1.
    (ξ : RBG 32) : IfEnds (Option (𝔹 32 × Fips204.PublicKey × PrivateKey)) := do
  -- 2., 3., 4.
  let some ξ := ξ | return none
  -- 5.
  return some (ξ, ← ML_DSA.KeyGen_internal ξ)

/-- 8.2: the expanded key, after the seed consistency check. -/
def expand : ML_DSA_PrivateKey → IfEnds (Option PrivateKey)
  | .seed ξ => do return some (← ML_DSA.KeyGen_internal ξ).2
  | .expandedKey sk => some (some sk)
  | .both ξ sk => do return if (← ML_DSA.KeyGen_internal ξ).2 = sk then some sk else none

/-- C.4: the public key regenerated from an expanded key, if `tr` and `t₀` are consistent with it. -/
def regenerate (sk : PrivateKey) : IfEnds (Option Fips204.PublicKey) := do
  let (ρ, _, tr, s₁, s₂, t₀) := skDecode sk
  let Â ← ExpandA ρ
  let t := (MatrixVectorNTT Â ((cast s₁).map NTT)).map NTTinv + cast s₂
  let pk := pkEncode ρ (Power2Round.vec t).1 fun i j => by
    simp only [Power2Round.vec, Fin.getElem_fin, Vector.getElem_ofFn]; exact (Power2Round_range _).1
  return if H pk 64 = tr ∧ (Power2Round.vec t).2 = t₀ then some pk else none

/-- Figure 1. -/
def Computeμ (pk : Fips204.PublicKey) (M : Bits) (ctx : Bytes := []) : 𝔹 64 :=
  H.bits (BytesToBits (H pk 64 ++ IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx) ++ M) 64

/-- Figure 2. -/
def Signμ_internal (sk : PrivateKey) (isExternalμ : Bool) (M' : cond isExternalμ (𝔹 64) Bits) (rnd : 𝔹 32) :
    IfEnds Signature :=
  let (_, _, tr, _) := skDecode sk
  -- 6.
  let μ : 𝔹 64 := match isExternalμ, M' with
    | true, M' => M'
    | false, (M' : Bits) => H.bits (BytesToBits tr ++ M') 64
  ML_DSA.Sign_μ sk μ rnd

/-- Figure 2. -/
def Signμ (sk : PrivateKey) (μ : Bytes) (rnd : RBG 32) : IfEnds (Option Signature) := do
  if h : μ.length ≠ 64 then return none else
  let some rnd := rnd | return none
  let sigma ← Signμ_internal sk true (first 64 μ) rnd
  return some sigma

end

/-- 6: the key passes the checks of 8.2 and C.4, and the field `publicKey` agrees with it. -/
def consistent (K : KeyPackage Algorithm) : IfEnds Bool := do
  let _ := K.algorithm.parameters
  let some sk ← expand K.privateKey | return false
  let some pk ← regenerate sk | return false
  return K.publicKey.all (· = pk)

/-- 3: the signature on the encoding of a value. -/
def sign (K : KeyPackage Algorithm) (toBeSigned : Value) (rnd : RBG 32) : IfEnds (Option SIGNED) := do
  let _ := K.algorithm.parameters
  let some M := toBeSigned.encode | return none
  let some sk ← expand K.privateKey | return none
  let some σ ← ML_DSA.Sign sk (BytesToBits M) [] rnd | return none
  return some ⟨toBeSigned, K.identifier, bitsOfBytesMsb σ⟩

/-- 3: the check of such a signature. -/
def verify (P : PublicKey Algorithm) (S : SIGNED) : IfEnds Bool := do
  let _ := P.algorithm.parameters
  if ¬takes SignatureAlgorithms S.algorithmIdentifier P.subjectPublicKeyInfo.algorithm then return false
  let some M := S.toBeSigned.encode | return false
  let some σ := octets _ S.signature | return false
  ML_DSA.Verify P.key (BytesToBits M) σ []

end Standards.Rfc9881
