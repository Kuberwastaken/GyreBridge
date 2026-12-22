import Witness

namespace Chain
open Standards Standards.Pkix Standards.X690 Standards.Rfc9881 GyreBridge
open Witness

/-- Our v3 profile. Broader PKIX policy is checked separately by OpenSSL. -/
def embedded (m : Bytes) : Option Bytes := do
  let .sequence (.constructed 0 [.integer 2] :: _ :: _ :: _ :: _ :: _ :: spki :: _) ←
    Value.decode m | none
  spki.encode

def detached (spki msg sig : Bytes) : Option Bool := do
  let info : SubjectPublicKeyInfo ← decode spki
  let k ← info.publicKey Algorithm
  let _ := k.algorithm.parameters
  let some σ := octets _ (bitsOfBytesMsb sig) | return false
  Fips204.ML_DSA.Verify k.key (Fips204.BytesToBits msg) σ []

def validates (spki msg sig : Bytes) : Prop :=
  ∃ (info : SubjectPublicKeyInfo) (k : Pkix.PublicKey Algorithm)
    (σ : @Fips204.Signature k.algorithm.parameters),
    decode spki = some info ∧ info.publicKey Algorithm = some k ∧
    σ.toList = sig ∧ @Fips204.ML_DSA.Verify k.algorithm.parameters _ k.key
      (Fips204.BytesToBits msg) σ [] = some true

theorem detached_sound {spki msg sig} (h : detached spki msg sig = some true) :
    validates spki msg sig := by
  simp only [detached, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨info,hi,k,hk,h⟩ := h
  split at h
  · rename_i s hs
    refine ⟨info,k,s,hi,hk,?_,h⟩
    unfold octets at hs
    split at hs
    · cases Option.some.inj hs
      apply bitsOfBytesMsb_inj
      rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_of_length_le (by omega)]
    · contradiction
  · contradiction

def approved (raw pk : Bytes) (slot : Byte) (c : Candidate) : Prop :=
  validates (issuer pk) c.msg c.sig ∧
  (∃ (a : Algorithm) (t : Value) (s : @Fips204.Signature a.parameters),
    t.encode = some c.msg ∧ s.toList = c.sig ∧ encode (wrap a t s) = some c.der) ∧
  (∃ a : Id, ∀ i, i ≠ a → witnessed raw pk slot c i)

theorem approved_of_accept {raw pk slot c} (h : accept raw pk slot c = true) :
    approved raw pk slot c := by
  obtain ⟨hs,_,a,e,v⟩ := sound h
  obtain ⟨info,k,s,t,hi,hk,eq,enc,der,ok⟩ := bytes_sound hs
  exact ⟨⟨info,k,s,hi,hk,eq,ok⟩,⟨k.algorithm,t,s,enc,eq,der⟩,
    ⟨a,fun i ne => ⟨a,e,ne,v i ne⟩⟩⟩

def bundle (raw pk : Bytes) (root leaf : Candidate) (msg sig : Bytes) : Bool :=
  accept raw pk 0 root && accept raw pk 1 leaf &&
  embedded root.msg == some (issuer pk) &&
  match embedded leaf.msg with
  | none => false
  | some spki => detached spki msg sig == some true

theorem bundle_sound {raw pk root leaf msg sig}
    (h : bundle raw pk root leaf msg sig = true) :
    (∀ i j, i ≠ j → key raw i ≠ key raw j) ∧
    embedded root.msg = some (issuer pk) ∧
    approved raw pk 0 root ∧ approved raw pk 1 leaf ∧
    ∃ spki, embedded leaf.msg = some spki ∧ validates spki msg sig := by
  simp only [bundle,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨r,l⟩,er⟩,v⟩ := h
  refine ⟨(sound r).2.1, er, approved_of_accept r, approved_of_accept l, ?_⟩
  cases e : embedded leaf.msg with
  | none => simp [e] at v
  | some spki => exact ⟨spki,rfl,detached_sound (by simpa [e] using v)⟩

#print axioms bundle_sound
end Chain
