import Standards.Rfc9881
import Standards.Basic.Lemmas

namespace GyreBridge
open Standards Standards.Pkix Standards.Rfc9881 Standards.X690 Standards.Fips204

theorem octets_roundtrip {n : Nat} (s : Vector Byte n) :
    octets n (bitsOfBytesMsb s) = some s := by
  unfold octets
  rw [dite_eq_left (by simp)]
  congr 1
  apply Vector.toList_inj.mp
  apply bitsOfBytesMsb_inj
  rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_of_length_le (by simp)]

def wrap (a : Algorithm) (t : Value) (sig : @Signature a.parameters) : SIGNED :=
  ⟨t, absent (KeyFormat.pk a).id, bitsOfBytesMsb sig⟩

theorem matches_id (a : Algorithm) :
    takes SignatureAlgorithms (absent (KeyFormat.pk a).id) (absent (KeyFormat.pk a).id) = true := by
  cases a <;> decide +kernel

theorem bridge (a : Algorithm) (pk : @Fips204.PublicKey a.parameters)
    (t : Value) (m : Bytes) (enc : t.encode = some m) (sig : @Signature a.parameters) :
    verify ⟨a, pk⟩ (wrap a t sig) =
      @ML_DSA.Verify a.parameters _ pk (BytesToBits m) sig [] := by
  simp only [verify, wrap, Pkix.PublicKey.subjectPublicKeyInfo, matches_id, enc,
    octets_roundtrip, not_true_eq_false, ite_false]

#print axioms GyreBridge.bridge
end GyreBridge
