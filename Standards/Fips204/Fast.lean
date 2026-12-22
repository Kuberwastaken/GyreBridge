import Standards.Basic.Recompile
import Standards.Fips204.Lemmas.Sampling

/-!
Twins of RejNTTPoly and RejBoundedPoly that squeeze once, proved equal to the definitions. The definitions that
call them are compiled again over the twins. Nothing here needs to be read for trust.
-/
namespace Standards.Fips204.Fast

theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := List.ext_getElem (by simp) (by simp)

def RejNTTPoly [Fips202.Functions] (ρ : 𝔹 34) : IfEnds Tq :=
  let s := G ρ 1008
  let a := ((List.finRange 336).map fun t => CoeffFromThreeBytes s[3 * t.val] s[3 * t.val + 1] s[3 * t.val + 2]).filterMap id
  if h : 256 ≤ a.length then some (first 256 a) else RejNTTPoly.while ⟨⟨ρ⟩, 0⟩ 0 0

@[csimp] theorem RejNTTPoly_eq : @Fips204.RejNTTPoly = @RejNTTPoly := by
  funext _ ρ
  simp only [RejNTTPoly]
  split
  · refine (RejNTTPoly_eq_some ..).2 ⟨336, ?_⟩
    simp only [toList_first, accepted, range_eq, List.flatMap_map, RejNTTPoly.candidates, ← List.map_eq_flatMap,
      Extendable.getElem]
    exact List.take_prefix ..
  · rfl

def RejBoundedPoly [ParameterSet] [Fips202.Functions] (ρ : 𝔹 66) : IfEnds Bounded :=
  let s := H ρ 408
  let a := ((List.finRange 408).flatMap fun t =>
    [CoeffFromHalfByte (s[t.val].toNat mod 16), CoeffFromHalfByte ⟨s[t.val].toNat / 16, by omega⟩]).filterMap id
  if h : 256 ≤ a.length then some (first 256 a) else RejBoundedPoly.while ⟨⟨ρ⟩, 0⟩ 0 0

@[csimp] theorem RejBoundedPoly_eq : @Fips204.RejBoundedPoly = @RejBoundedPoly := by
  funext _ _ ρ
  simp only [RejBoundedPoly]
  split
  · refine (RejBoundedPoly_eq_some ..).2 ⟨408, ?_⟩
    simp only [toList_first, accepted, range_eq, List.flatMap_map, RejBoundedPoly.candidates, Extendable.getElem]
    exact List.take_prefix ..
  · rfl

end Fast

recompile ExpandA ExpandS ML_DSA.KeyGen_internal ML_DSA.Sign_μ ML_DSA.Sign_internal ML_DSA.Verify_μ
  ML_DSA.Verify_internal ML_DSA.KeyGen ML_DSA.Sign ML_DSA.Verify HashML_DSA.Sign HashML_DSA.Verify

end Standards.Fips204
