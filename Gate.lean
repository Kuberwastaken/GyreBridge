import Bridge

namespace GyreBridge
open Standards Standards.Pkix Standards.Rfc9881 Standards.X690 Standards.Fips204

/-- The trusted input is a typed issuer key and the intended TBS bytes. The
    certificate and its signature can come from an arbitrary coordinator. -/
def release (a : Algorithm) (pk : @Fips204.PublicKey a.parameters)
    (m der : Bytes) (sig : @Signature a.parameters) : Bool :=
  match Value.decode m with
  | none => false
  | some t =>
    let s := wrap a t sig
    encode s == some der && verify ⟨a, pk⟩ s == some true

theorem decoded {m : Bytes} {t : Value} (h : Value.decode m = some t) :
    t.encode = some m := by
  unfold Value.decode at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, v, _, hv⟩ := h
  split at hv
  · cases Option.some.inj hv
    assumption
  · contradiction

/-- Exact characterization, including the reverse implication. -/
theorem release_iff (a : Algorithm) (pk : @Fips204.PublicKey a.parameters)
    (m der : Bytes) (sig : @Signature a.parameters) :
    release a pk m der sig = true ↔
    ∃ t, Value.decode m = some t ∧ t.encode = some m ∧
      encode (wrap a t sig) = some der ∧
      @ML_DSA.Verify a.parameters _ pk (BytesToBits m) sig [] = some true := by
  cases he : Value.decode m with
  | none => simp [release, he]
  | some t =>
    have ht := decoded he
    simp [release, he, ht, bridge a pk t m ht sig]

theorem unique_der (a : Algorithm) (pk : @Fips204.PublicKey a.parameters)
    (m d₁ d₂ : Bytes) (sig : @Signature a.parameters)
    (h₁ : release a pk m d₁ sig = true) (h₂ : release a pk m d₂ sig = true) :
    d₁ = d₂ := by
  obtain ⟨t, ht, _, h, _⟩ := (release_iff ..).mp h₁
  obtain ⟨u, hu, _, g, _⟩ := (release_iff ..).mp h₂
  cases Option.some.inj (ht.symm.trans hu)
  exact Option.some.inj (h.symm.trans g)

#print axioms GyreBridge.release_iff
#print axioms GyreBridge.unique_der
end GyreBridge

open Standards Standards.Pkix Standards.X690 Standards.Rfc9881 GyreBridge

def checkSigned (spki der tbs sig : Bytes) : Option Bool := do
  let info : SubjectPublicKeyInfo ← decode spki
  let key ← info.publicKey Algorithm
  let cert : SIGNED ← decode der
  guard (cert.toBeSigned.encode == some tbs)
  guard (cert.signature == bitsOfBytesMsb sig)
  let _ := key.algorithm.parameters
  let some σ := octets _ cert.signature | return false
  return release key.algorithm key.key tbs der σ

/-- Soundness of the actual byte entry point for any candidate, independent of
    who produced it. This is a signature statement, not certificate policy. -/
theorem bytes_sound {spki der tbs sig : Bytes}
    (h : checkSigned spki der tbs sig = some true) :
    ∃ (info : SubjectPublicKeyInfo) (key : Pkix.PublicKey Algorithm)
      (σ : @Fips204.Signature key.algorithm.parameters) (t : Value),
      decode spki = some info ∧ info.publicKey Algorithm = some key ∧
      σ.toList = sig ∧ t.encode = some tbs ∧
      encode (wrap key.algorithm t σ) = some der ∧
      @Fips204.ML_DSA.Verify key.algorithm.parameters _ key.key
        (Fips204.BytesToBits tbs) σ [] = some true := by
  simp only [checkSigned, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, k, hk, c, _, _, _, _, hg, h⟩ := h
  split at h
  · rename_i s hs
    have eq := Option.some.inj h
    obtain ⟨t, _, ht, hd, hv⟩ := (release_iff ..).mp eq
    refine ⟨i, k, s, t, hi, hk, ?_, ht, hd, hv⟩
    apply bitsOfBytesMsb_inj
    simp [guard] at hg
    rw [← hg]
    unfold octets at hs
    split at hs
    · cases Option.some.inj hs
      rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_of_length_le (by omega)]
    · contradiction
  · contradiction
#print axioms bytes_sound
