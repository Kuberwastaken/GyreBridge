import Standards.Fips204.Lemmas
import Standards.X690
import Theorems.Fips204.Ring

/-! Signatures made with a generated key are accepted (6.3). -/
namespace Standards.Fips204
variable [P : ParameterSet] [F : Fips202.Functions]

/-- The keys encode `ρ`, short `s₁` and `s₂`, and the two parts of `t = As₁ + s₂`. -/
theorem KeyGen_internal_spec {ξ pk sk} (h : ML_DSA.KeyGen_internal ξ = some (pk, sk)) : ∃ ρ K Â s₁ s₂ t₁ t₀,
    ExpandA ρ = some Â ∧ pkDecode pk = (ρ, t₁) ∧ skDecode sk = (ρ, K, H pk 64, s₁, s₂, t₀) ∧ ‖s₁‖∞ ≤ η ∧ ‖s₂‖∞ ≤ η ∧
      (MatrixVectorNTT Â ((cast s₁).map NTT)).map NTTinv + cast s₂ = cast (t₁.map (·.map (· * 2 ^ d))) + cast t₀ := by
  have short {m} (s : Vector Bounded m) : ‖Bounded.val s‖∞ ≤ η := by
    simp only [norm_le_iff, norm_int, Bounded.val, Fin.getElem_fin, Vector.getElem_map]
    intro i j; have := s[i.val][j.val].2; omega
  simp only [ML_DSA.KeyGen_internal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨Â, hA, s, -, rfl, rfl⟩ := h
  refine ⟨_, _, Â, _, _, _, _, hA, pkDecode_pkEncode .., skDecode_skEncode .., short _, short _, ?_⟩
  generalize _ + cast _ = t
  ext i hi j hj
  have := (Power2Round_spec t[i][j]).1
  have := t[i][j].isLt
  simp only [cast, R.cast, Power2Round.vec, Vector.getElem_add, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin,
    Fin.val_add, val_mod, q] at *
  omega

omit P F in
private theorem weight {τ c} (h : Ball τ c) : ∑ i : Fin 256, c[i].natAbs = τ := by
  have (l : List ℤ) (hl : ∀ x ∈ l, -1 ≤ x ∧ x ≤ 1) : (l.map Int.natAbs).sum = l.countP (· ≠ 0) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have := hl x (by simp)
      rw [List.map_cons, List.sum_cons, ih fun y hy => hl y (by simp [hy]), List.countP_cons]
      split <;> simp at * <;> omega
  rw [← h.2, ← Vector.countP_toList, ← this c.toList fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.1 (Vector.mem_toList_iff.1 hx); exact h.1 ⟨i, hi⟩, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by rw [List.length_ofFn, List.length_map, Vector.length_toList]) fun i _ _ => by
    rw [List.getElem_ofFn, List.getElem_map]; rfl

omit F in
/-- The product of a challenge and a short vector has a norm of at most `β`. -/
theorem norm_challenge {c : R} (hc : Ball τ c) {m} {s : Vector R m} (hs : ‖s‖∞ ≤ η) :
    ‖(ScalarVectorNTT (NTT c.cast) ((cast s).map NTT)).map NTTinv‖∞ ≤ β := by
  rw [norm_le_iff] at *
  intro i
  simp only [ScalarVectorNTT, cast, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
  exact (norm_mul ..).trans (weight hc ▸ Nat.mul_le_mul_left _ (hs i))

omit F in
/-- The hint of Algorithm 7 recovers the commitment from `w - cs₂ + ct₀`. -/
theorem UseHint_vec {w cs₂ ct₀ : Vector Rq k} (h₁ : ‖cs₂‖∞ ≤ β) (h₂ : ‖LowBits.vec (w - cs₂)‖∞ < γ₂ - β)
    (h₃ : ‖ct₀‖∞ < γ₂) : UseHint.vec (MakeHint.vec (-ct₀) (w - cs₂ + ct₀)) (w - cs₂ + ct₀) = HighBits.vec w := by
  ext i hi j hj
  have entry {S} [InfinityNorm S] (v : Vector (Vector S 256) k) : ‖v[i][j]‖∞ ≤ ‖v‖∞ :=
    (le_norm v[i] ⟨j, hj⟩).trans (le_norm v ⟨i, hi⟩)
  have neg (x : Z q) : ‖-x‖∞ ≤ ‖x‖∞ := by
    have := (norm_Z_le_iff x _).1 le_rfl; have := x.isLt
    simp only [norm_Z_le_iff, Fin.val_neg, q] at *; split <;> omega
  have := entry ct₀; have := neg ct₀[i][j]; have := entry cs₂; have := entry (LowBits.vec (w - cs₂))
  simp only [HighBits.vec, LowBits.vec, UseHint.vec, MakeHint.vec, Vector.getElem_ofFn, Fin.getElem_fin,
    Vector.getElem_add, Vector.getElem_sub, Vector.getElem_neg] at *
  rw [UseHint_MakeHint _ _ (by omega), add_neg_cancel_right, ← HighBits_add _ cs₂[i][j] β (by omega) (by omega),
    sub_add_cancel]

attribute [local irreducible] NTT NTTinv MatrixVectorNTT ScalarVectorNTT in
theorem Verify_Sign_μ {ξ pk sk μ rnd σ} (hk : ML_DSA.KeyGen_internal ξ = some (pk, sk))
    (hs : ML_DSA.Sign_μ sk μ rnd = some σ) : ML_DSA.Verify_μ pk μ σ = some true := by
  obtain ⟨ρ, K, Â, s₁, s₂, t₁, t₀, hA, hpk, hsk, -, h₂, ht⟩ := KeyGen_internal_spec hk
  simp only [ML_DSA.Sign_μ, hsk, hA, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Sign_while_eq_some] at hs
  obtain ⟨a, ⟨n, ha, -⟩, rfl⟩ := hs
  simp only [ML_DSA.Sign_internal.attempt, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
  obtain ⟨c, hc, ha⟩ := ha
  split at ha; · cases ha
  split at ha; · cases ha
  rename_i check₁ check₂
  obtain rfl := Option.some.inj (Option.some.inj ha)
  simp only [ML_DSA.Verify_μ, hpk, sigDecode_sigEncode, hA, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, decide_eq_true_eq]
  have hcs := norm_challenge (SampleInBall_mem hc) h₂
  have back (z : Vector Rq ℓ) : cast (z.map (·.map (·.val mod± q))) = z := by
    ext i hi j hj
    have := modPM_spec z[i][j].val q
    have := z[i][j].isLt
    simp only [cast, R.cast, Vector.getElem_map, val_mod, q] at *; omega
  have norm (z : Vector Rq ℓ) : ‖z.map (·.map (·.val mod± q))‖∞ ≤ ‖z‖∞ := by
    simp only [norm_le_iff, Fin.getElem_fin, Vector.getElem_map]
    exact fun i j => (le_norm z[i] j).trans (le_norm z i)
  refine ⟨(norm _).trans_lt (by omega), ?_⟩
  simp only [back, approx_eq _ _ _ _ _ _ _ ht, 
    UseHint_vec hcs (not_le.1 (not_or.1 check₁).2) (not_le.1 (not_or.1 check₂).1)]

/-- What an accepted signature satisfies: the hint is properly encoded and has at most `ω` ones, and `z` is small. -/
theorem Verify_μ_checks {pk μ σ} (h : ML_DSA.Verify_μ pk μ σ = some true) : ∃ ctilde z h,
    sigDecode σ = (ctilde, z, some h) ∧ ones h ≤ ω ∧ ‖z‖∞ < γ₁ - β := by
  rcases e : sigDecode σ with ⟨ctilde, z, _ | hint⟩ <;>
    simp only [ML_DSA.Verify_μ, e, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      decide_eq_true_eq, Bool.false_eq_true] at h
  obtain ⟨_, -, _, -, h, -⟩ := h
  obtain ⟨hz, -⟩ := sigEncode_sigDecode e
  exact ⟨_, _, _, rfl, hz.2, h⟩

/-- A signature is accepted if and only if the hint is properly encoded, `z` is small and the commitment hash matches. -/
theorem Verify_μ_eq_true (pk μ σ) : ML_DSA.Verify_μ pk μ σ = some true ↔ ∃ ctilde z h Â c,
    sigDecode σ = (ctilde, z, some h) ∧ ExpandA (pkDecode pk).1 = some Â ∧ SampleInBall ctilde = some c ∧
      ‖z‖∞ < γ₁ - β ∧ ∃ range, ctilde = H (μ ++ w1Encode (UseHint.vec h ((MatrixVectorNTT Â ((cast z).map NTT)).map NTTinv -
        (ScalarVectorNTT (NTT c.cast) ((cast ((pkDecode pk).2.map (·.map (· * 2 ^ d)))).map NTT)).map NTTinv)) range)
        (lam / 4) := by
  have sub (u v : Vector Tq k) : (u - v).map NTTinv = u.map NTTinv - v.map NTTinv := by
    obtain ⟨Φ, -, hΦ⟩ := NTT_isomorphism
    ext1
    exact Rq.element_bijective.1 (by simp [Rq.element_add, ← hΦ, Tq.element_ring])
  rcases e : sigDecode σ with ⟨ctilde, z, _ | hint⟩ <;>
    simp only [ML_DSA.Verify_μ, e, sub, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      decide_eq_true_eq, Bool.false_eq_true, Prod.mk.injEq, reduceCtorEq, and_false, false_and, exists_false]
  refine ⟨fun ⟨Â, hA, c, hc, hz, h⟩ => ⟨_, _, _, Â, c, ⟨rfl, rfl, rfl⟩, hA, hc, hz, _, h⟩, ?_⟩
  rintro ⟨_, _, _, Â, c, ⟨rfl, rfl, rfl⟩, hA, hc, hz, _, h⟩
  exact ⟨Â, hA, c, hc, hz, h⟩

omit F in
/-- Inputs of other lengths are refused, and the others are passed on unchanged. -/
theorem LengthChecked_eq (Verify : PublicKey → Signature → IfEnds Bool) (pk σ : Bytes) :
    (∀ pk' σ', pk = pk'.toList → σ = σ'.toList → LengthChecked Verify pk σ = Verify pk' σ') ∧
    ((∀ (pk' : PublicKey) (σ' : Signature), pk = pk'.toList → σ ≠ σ'.toList) → LengthChecked Verify pk σ = some false) := by
  unfold LengthChecked
  constructor
  · rintro pk σ rfl rfl
    rw [dif_yes ⟨by simp, by simp⟩]; congr 1 <;> ext1 <;> simp
  · intro h
    exact dif_no (fun ⟨h₁, h₂⟩ => h (first _ pk h₁.ge) (first _ σ h₂.ge) 
      (List.take_of_length_le h₁.le).symm (List.take_of_length_le h₂.le).symm) ..

theorem Verify_Sign_internal {ξ pk sk M' rnd σ} (hk : ML_DSA.KeyGen_internal ξ = some (pk, sk))
    (hs : ML_DSA.Sign_internal sk M' rnd = some σ) : ML_DSA.Verify_internal pk M' σ = some true := by
  obtain ⟨_, _, _, _, _, _, _, -, -, hsk, -⟩ := KeyGen_internal_spec hk
  rw [ML_DSA.Sign_internal, hsk] at hs
  exact Verify_Sign_μ hk hs

private theorem KeyGen_internal_of {ξ pk sk} (h : ML_DSA.KeyGen ξ = some (some (pk, sk))) :
    ∃ ξ, ML_DSA.KeyGen_internal ξ = some (pk, sk) := by
  cases ξ <;> simp [ML_DSA.KeyGen, Option.bind_eq_some_iff] at h; exact ⟨_, h⟩

/-- A signature of ML-DSA is accepted, whether hedged or deterministic. -/
theorem Verify_Sign {ξ pk sk M ctx rnd σ} (hk : ML_DSA.KeyGen ξ = some (some (pk, sk)))
    (hs : ML_DSA.Sign sk M ctx rnd = some (some σ)) : ML_DSA.Verify pk M σ ctx = some true := by
  obtain ⟨ξ, hk⟩ := KeyGen_internal_of hk
  by_cases h : ctx.length > 255 <;> cases rnd <;> simp [ML_DSA.Sign, h, Option.bind_eq_some_iff] at hs
  simpa [ML_DSA.Verify, h] using Verify_Sign_internal hk hs

/-- A signature of HashML-DSA is accepted, whether hedged or deterministic. -/
theorem HashVerify_HashSign {ξ pk sk M ctx PH rnd σ h} (hk : ML_DSA.KeyGen ξ = some (some (pk, sk)))
    (hs : HashML_DSA.Sign sk M ctx PH rnd h = some (some σ)) : HashML_DSA.Verify pk M σ ctx PH h = some true := by
  obtain ⟨ξ, hk⟩ := KeyGen_internal_of hk
  by_cases h : ctx.length > 255 <;> cases rnd <;> simp [HashML_DSA.Sign, h, Option.bind_eq_some_iff] at hs
  simpa [HashML_DSA.Verify, h] using Verify_Sign_internal hk hs

omit P in
/-- The three constants are the DER encodings of the object identifiers in the comments of the text. -/
theorem OID_eq (M : Bits) : ∀ x ∈ [(PreHash.SHA_256, 1), (.SHA_512, 3), (.SHAKE128, 11)], ∀ h,
    some (x.1.switch M h).1 = (X690.Value.oid [2, 16, 840, 1, 101, 3, 4, 2, x.2]).encode := by
  simp only [List.forall_mem_cons, PreHash.switch]
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, by simp⟩ <;> decide +kernel

end Standards.Fips204
