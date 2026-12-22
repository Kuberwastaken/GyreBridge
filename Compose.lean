import Bridge
import Theorems.Fips204.Correctness

namespace GyreBridge
open Standards Standards.Pkix Standards.Rfc9881 Standards.X690 Standards.Fips204

/-- End-to-end correctness for a key package expanding to a generated FIPS key.
    Signing success is required. No termination or threshold protocol claim. -/
theorem sign_verify (K : KeyPackage Algorithm) (t : Value) (rnd ξ : RBG 32)
    (pk : @Fips204.PublicKey K.algorithm.parameters)
    (sk : @Fips204.PrivateKey K.algorithm.parameters) (s : SIGNED)
    (keygen : @ML_DSA.KeyGen K.algorithm.parameters _ ξ = some (some (pk,sk)))
    (expansion : @expand K.algorithm.parameters K.privateKey = some (some sk))
    (signed : sign K t rnd = some (some s)) :
    verify ⟨K.algorithm, pk⟩ s = some true := by
  cases h : t.encode with
  | none => simp [sign, h] at signed
  | some m =>
    cases hs : @ML_DSA.Sign K.algorithm.parameters _ sk (BytesToBits m) [] rnd with
    | none => simp [sign, h, expansion, hs] at signed
    | some result =>
      cases result with
      | none => simp [sign, h, expansion, hs] at signed
      | some sig =>
        have eq : wrap K.algorithm t sig = s := by
          simpa [sign, h, expansion, hs, wrap, KeyPackage.identifier] using signed
        rw [← eq, bridge _ _ _ m h]
        exact @Verify_Sign K.algorithm.parameters _ _ _ _ _ _ _ _ keygen hs

#print axioms GyreBridge.sign_verify
end GyreBridge
