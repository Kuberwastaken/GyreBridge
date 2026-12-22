import Standards.Fips204.Lemmas.Norm
import Standards.Fips204.Lemmas.NTT
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.IntervalCases

/-! The rings of FIPS 204 and the number-theoretic transform. -/
namespace Standards.Fips204
open Polynomial

/-- An element of `ℤ_q` in Mathlib's ring. -/
def residue (x : Z q) : ZMod q := x.val

private theorem residue_eq (x : Z q) : residue x = (show ZMod q from x) := ZMod.natCast_zmod_val (n := q) x

theorem residue_bijective : residue.Bijective := by
  rw [show residue = id from funext residue_eq]; exact Function.bijective_id

/-- Arithmetic in `Z q` is that of the ring, and an integer is cast to its congruence class. -/
theorem residue_ring (x y : Z q) (a : ℤ) : residue (x + y) = residue x + residue y ∧
    residue (x - y) = residue x - residue y ∧ residue (x * y) = residue x * residue y ∧
    residue (-x) = -residue x ∧ residue (a mod q) = a := by
  refine ⟨by simp only [residue_eq]; rfl, by simp only [residue_eq]; rfl, by simp only [residue_eq]; rfl,
    by simp only [residue_eq]; rfl, ?_⟩
  rw [residue, val_mod, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ZMod.intCast_mod]

@[simp] private theorem residue_add (x y) : residue (x + y) = residue x + residue y := (residue_ring x y 0).1
@[simp] private theorem residue_sub (x y) : residue (x - y) = residue x - residue y := (residue_ring x y 0).2.1
@[simp] private theorem residue_mul (x y) : residue (x * y) = residue x * residue y := (residue_ring x y 0).2.2.1
@[simp] private theorem residue_neg (x) : residue (-x) = -residue x := (residue_ring x 0 0).2.2.2.1
@[simp] private theorem residue_mod (a : ℤ) : residue (a mod q) = a := (residue_ring 0 0 a).2.2.2.2
@[simp] private theorem residue_zero : residue 0 = 0 := rfl

/-- The polynomial with the coefficients `w`. -/
noncomputable def poly (w : Rq) : (ZMod q)[X] := ∑ j : Fin 256, C (residue w[j]) * X ^ j.val

/-- `ζ_i = ζ^(2 BitRev8(i) + 1)`. -/
def root (i : Fin 256) : ZMod q := ζ ^ (2 * BitRev8 i + 1)

private theorem ζ_pow_256 : (ζ : ZMod q) ^ 256 = -1 := by decide +kernel

private theorem root_pow (i) : root i ^ 256 = -1 := by
  rw [root, ← pow_mul, mul_comm, pow_mul, ζ_pow_256, pow_succ, pow_mul]; simp

private theorem residue_zeta (m : ℕ) : residue (zeta m) = ζ ^ BitRev8 (.ofNat 256 m) := by
  simp [zeta, zetas]; rfl

/-- The value at `x` of the polynomial with the `len` coefficients from `start` on. -/
private def value (x : ZMod q) (f : Vector (Z q) 256) (start len : ℕ) : ZMod q :=
  ∑ j ∈ Finset.range len, residue (entry f (start + j)) * x ^ j

private theorem entry_layer {len lo hi f} (b r : ℕ) (hr : r < 2 * len) (h : 2 * len * b + r < 256) :
    entry (layer len lo hi f) (2 * len * b + r) =
      if r < len then lo b (entry f (2 * len * b + r)) (entry f (2 * len * b + r + len))
      else hi b (entry f (2 * len * b + r - len)) (entry f (2 * len * b + r)) := by
  rw [entry_eq _ _ h, layer, Vector.getElem_ofFn]
  simp only [Nat.mul_add_div (show 0 < 2 * len by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr,
    add_zero]

/-- A pass reduces a block modulo `X^len - z` into its lower half, and modulo `X^len + z` into its upper half. -/
private theorem value_forward (x f len b e) (he : e < 2) (h : 2 * len * b + 2 * len ≤ 256)
    (hx : x ^ len = (-1) ^ e * residue (zeta (128 / len + b))) :
    value x (forward f len) (len * (2 * b + e)) len = value x f (2 * len * b) (2 * len) := by
  rw [value, value, two_mul len, Finset.sum_range_add, ← Finset.sum_add_distrib, ← two_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [forward, show len * (2 * b + e) + j = 2 * len * b + (len * e + j) by ring,
    entry_layer _ _ (by interval_cases e <;> omega) (by interval_cases e <;> omega), pow_add, hx]
  interval_cases e
  · simp [hj, add_assoc, add_comm j]; ring
  · simp [show ¬ len + j < len by omega, show 2 * len * b + (len + j) - len = 2 * len * b + j by omega]; ring

/-- Equations 2.1 and 7.1, with `ζ_i` as in NIST's potential update. -/
theorem NTT_eval (w : Rq) (i : Fin 256) : residue (NTT w)[i] = (poly w).eval (root i) := by
  have table : ∀ s ∈ [0, 1, 2, 3, 4, 5, 6, 7], ∀ i : Fin 256, (2 * BitRev8 i + 1) * 2 ^ s % 512 =
      256 * (i.val / 2 ^ s % 2) + BitRev8 (.ofNat 256 (128 / 2 ^ s + i / 2 ^ s / 2)) := by
    simp only [(BitRev8_eq _).2]; decide +kernel
  have step (s : ℕ) (hs : s ∈ [0, 1, 2, 3, 4, 5, 6, 7]) (g) :
      value (root i) (forward g (2 ^ s)) (2 ^ s * (i / 2 ^ s)) (2 ^ s) =
      value (root i) g (2 ^ (s + 1) * (i / 2 ^ (s + 1))) (2 ^ (s + 1)) := by
    have := value_forward (root i) g (2 ^ s) (i / 2 ^ s / 2) (i / 2 ^ s % 2) (by omega)
      (by have := i.isLt; fin_cases hs <;> omega) (by
        rw [root, ← pow_mul, pow_eq_pow_mod _ (show (ζ : ZMod q) ^ 512 = 1 by decide +kernel), table s hs, pow_add,
          pow_mul, ζ_pow_256, residue_zeta])
    rw [Nat.div_add_mod] at this
    rw [this, Nat.div_div_eq_div_mul, ← pow_succ, ← pow_succ']
  have first : residue (NTT w)[i] = value (root i) (NTT w) (2 ^ 0 * (i / 2 ^ 0)) (2 ^ 0) := by
    simp [value, entry_eq]
  have last : value (root i) w (2 ^ 8 * (i / 2 ^ 8)) (2 ^ 8) = (poly w).eval (root i) := by
    simp [value, poly, Finset.sum_range, entry_eq, Nat.div_eq_of_lt i.isLt, eval_finsetSum]
  rw [first, ← last, NTT_eq]
  exact (step 0 (by decide) _).trans <| (step 1 (by decide) _).trans <| (step 2 (by decide) _).trans <|
    (step 3 (by decide) _).trans <| (step 4 (by decide) _).trans <| (step 5 (by decide) _).trans <|
    (step 6 (by decide) _).trans (step 7 (by decide) _)

private theorem backward_forward (len : ℕ) (hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) (c : Z q) (f) :
    backward (c • forward f len) len = (2 * c) • f := by
  have table : ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128], ∀ b < 128 / len,
      BitRev8 (.ofNat 256 (256 / len - (b + 1))) + BitRev8 (.ofNat 256 (128 / len + b)) = 256 := by
    simp only [(BitRev8_eq _).2]; decide +kernel
  have smul (c : Z q) (f x) : entry (c • f) x = c * entry f x := by
    by_cases h : x < 256 <;> simp [entry, h]
  ext1 x hx
  have pos : 0 < 2 * len := by fin_cases hl <;> decide
  have hr := Nat.mod_lt x pos
  have hb : 2 * len * (x / (2 * len)) + 2 * len ≤ 256 := by fin_cases hl <;> omega
  have := congrArg ((ζ : ZMod q) ^ ·) (table len hl (x / (2 * len)) (by fin_cases hl <;> omega))
  simp only [pow_add, ζ_pow_256, ← residue_zeta] at this
  rw [← entry_eq, ← entry_eq, ← Nat.div_add_mod x (2 * len)]
  generalize x / (2 * len) = b at *; generalize x % (2 * len) = r at *
  rw [backward, entry_layer _ _ hr (by omega)]
  refine residue_bijective.1 ?_
  have two : residue 2 = 2 := rfl
  split
  · rw [smul, smul, forward, add_assoc, entry_layer _ _ hr (by omega), entry_layer _ _ (by omega) (by omega)]
    simp [*, ← add_assoc]; ring
  · rw [smul, smul, forward, Nat.add_sub_assoc (by omega), entry_layer _ _ hr (by omega),
      entry_layer _ (r - len) (by omega) (by omega)]
    simp only [show r - len < len by omega, show 2 * len * b + (r - len) + len = 2 * len * b + r by omega,
      Nat.add_sub_assoc (show len ≤ r by omega), *, ↓reduceIte, residue_add, residue_sub, residue_mul, residue_neg]
    linear_combination (-2 * residue c * residue (entry f (2 * len * b + r))) * this

theorem NTTinv_NTT (w : Rq) : NTTinv (NTT w) = w := by
  have one (c : Z q) (h : c = 1) (g : Rq) : c • g = g := by subst h; ext1; simp
  rw [NTTinv_eq, NTT_eq]
  simp only [List.foldl]
  rw [← one 1 rfl (forward _ 1)]
  iterate 8 rw [backward_forward _ (by decide)]
  ext1; simp only [Vector.getElem_map, Vector.getElem_smul, smul_eq_mul, ← mul_assoc]
  exact (congrArg (· * _) (by decide +kernel)).trans (one_mul _)

private instance {α n} [Finite α] : Finite (Vector α n) :=
  .of_injective (fun v (i : Fin n) => v[i]) fun _ _ h => Vector.ext fun i hi => congrFun h ⟨i, hi⟩

theorem NTT_NTTinv (ŵ : Tq) : NTT (NTTinv ŵ) = ŵ :=
  Function.LeftInverse.rightInverse_of_surjective NTTinv_NTT
    (Finite.surjective_of_injective (Function.LeftInverse.injective NTTinv_NTT)) ŵ

/-- `R_q` and `T_q` as rings. -/
abbrev Rq.Ring := AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])
abbrev Tq.Ring := Fin 256 → ZMod q

/-- The elements that arrays represent. -/
noncomputable def Rq.element (w : Rq) : Rq.Ring := .mk _ (poly w)
def Tq.element (ŵ : Tq) : Tq.Ring := fun i => residue ŵ[i]

theorem Tq.element_bijective : Tq.element.Bijective := by
  refine ⟨fun a b h => Vector.ext fun i hi => residue_bijective.1 (congrFun h ⟨i, hi⟩), fun y => ?_⟩
  choose r hr using residue_bijective.2
  exact ⟨.ofFn fun i => r (y i), funext fun i => by simp [Tq.element, hr]⟩

/-- Algorithms 44 and 45 are the operations of `T_q`, and so is the subtraction of arrays. -/
theorem Tq.element_ring (a b : Tq) : (AddNTT a b).element = a.element + b.element ∧
    (MultiplyNTT a b).element = a.element * b.element ∧ Tq.element (a - b) = a.element - b.element := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [Tq.element]

/-- Arrays are added, subtracted and negated as elements of `R_q`. -/
theorem Rq.element_add (a b : Rq) : Rq.element (a + b) = a.element + b.element ∧
    Rq.element (a - b) = a.element - b.element ∧ Rq.element (-a) = -a.element := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Rq.element, poly, add_mul, sub_mul, Finset.sum_add_distrib]

/-- The map from `R_q` to `T_q` that evaluates at each `ζ_i`. -/
noncomputable def evaluate : Rq.Ring →+* Tq.Ring :=
  RingHom.pi fun i => AdjoinRoot.lift (RingHom.id _) (root i) (by simp [root_pow])

theorem evaluate_element (w : Rq) : evaluate w.element = (NTT w).element := by
  funext i
  rw [Tq.element, NTT_eval, evaluate, RingHom.pi_apply, Rq.element, AdjoinRoot.lift_mk, eval₂_id]

theorem Rq.element_bijective : Rq.element.Bijective := by
  refine ⟨fun f g h => ?_, fun y => ?_⟩
  · refine Function.LeftInverse.injective NTTinv_NTT (Tq.element_bijective.1 ?_)
    rw [← evaluate_element, h, evaluate_element]
  · have : Fact (1 < q) := ⟨by decide⟩
    have monic : (X ^ 256 + 1 : (ZMod q)[X]).Monic := by monicity!
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    choose r hr using residue_bijective.2
    have degree : (X ^ 256 + 1 : (ZMod q)[X]).natDegree = 256 := by compute_degree!
    have := (natDegree_modByMonic_lt p monic fun h => by simp [h] at degree).trans_eq degree
    refine ⟨.ofFn fun j => r ((p %ₘ (X ^ 256 + 1)).coeff j), ?_⟩
    rw [← AdjoinRoot.mk_leftInverse monic (.mk _ p), AdjoinRoot.modByMonicHom_mk]
    conv_rhs => rw [as_sum_range' _ _ this]
    simp only [Rq.element, poly, Fin.getElem_fin, Vector.getElem_ofFn, hr, C_mul_X_pow_eq_monomial, Finset.sum_range]

/-- The NTT is an isomorphism of rings, and Algorithm 42 is its inverse. -/
theorem NTT_isomorphism : ∃ Φ : Rq.Ring ≃+* Tq.Ring,
    (∀ w : Rq, Φ w.element = (NTT w).element) ∧ ∀ ŵ : Tq, Φ.symm ŵ.element = (NTTinv ŵ).element := by
  have : Function.Bijective evaluate := by
    rw [← Function.Bijective.of_comp_iff _ Rq.element_bijective, show evaluate ∘ Rq.element = Tq.element ∘ NTT from
      funext evaluate_element]
    exact Tq.element_bijective.comp (Function.bijective_iff_has_inverse.2 ⟨_, NTTinv_NTT, NTT_NTTinv⟩)
  refine ⟨.ofBijective _ this, evaluate_element, fun g => ?_⟩
  rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, evaluate_element, NTT_NTTinv]

/-- Equation 2.2: `c` is the product of `a` and `b` if and only if `NTT(c) = NTT(a) ∘ NTT(b)`. -/
theorem NTT_mul (a b c : Rq) : c.element = a.element * b.element ↔ NTT c = MultiplyNTT (NTT a) (NTT b) := by
  obtain ⟨Φ, hΦ, -⟩ := NTT_isomorphism
  rw [← Φ.injective.eq_iff, map_mul, hΦ, hΦ, hΦ, ← (Tq.element_ring ..).2.1, Tq.element_bijective.1.eq_iff]

/-- The matrix form of Equation 2.2. -/
theorem NTT_matrix_mul {K L M : ℕ} (A : Matrix (Fin K) (Fin L) Rq.Ring) (B : Matrix (Fin L) (Fin M) Rq.Ring) :
    (A * B).map evaluate = A.map evaluate * B.map evaluate := Matrix.map_mul

private theorem element_MatrixVectorNTT {k ℓ} (M : Vector (Vector Tq ℓ) k) (v : Vector Tq ℓ) (i : ℕ) (h : i < k) :
    (MatrixVectorNTT M v)[i].element = ∑ j : Fin ℓ, M[i][j].element * v[j].element := by
  have (l : List (Fin ℓ)) (w : Tq) : Tq.element (l.foldl (fun w j => w + MultiplyNTT M[i][j] v[j]) w) =
      w.element + (l.map fun j => M[i][j].element * v[j].element).sum := by
    induction l generalizing w with
    | nil => simp
    | cons j l ih => rw [List.foldl_cons, ih, ← AddNTT_eq]; simp [Tq.element_ring, add_assoc]
  rw [getElem_MatrixVectorNTT, this, ← Fin.sum_univ_def, show Tq.element 0 = 0 by funext; simp [Tq.element], zero_add]

/-- Algorithms 46 to 48 are the operations of linear algebra over `T_q`. -/
theorem element_products {k ℓ : ℕ} (c : Tq) (M : Vector (Vector Tq ℓ) k) (v w : Vector Tq ℓ) :
    let M' : Matrix (Fin k) (Fin ℓ) Tq.Ring := .of fun i j => M[i][j].element
    let e {m : ℕ} (v : Vector Tq m) (i : Fin m) := v[i].element
    e (AddVectorNTT v w) = e v + e w ∧ e (ScalarVectorNTT c v) = c.element • e v ∧
      e (MatrixVectorNTT M v) = M'.mulVec (e v) := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
    simp [Tq.element_ring, element_MatrixVectorNTT, Matrix.mulVec, dotProduct]

/-- The expressions of Algorithms 6 to 8 are the products `A v`, where `A = NTT⁻¹(Â)`, and `c v` over `R_q`. -/
theorem element_NTTinv_products {k ℓ : ℕ} (c : Rq) (Â : Vector (Vector Tq ℓ) k) (v : Vector Rq ℓ) :
    let A : Matrix (Fin k) (Fin ℓ) Rq.Ring := .of fun i j => (NTTinv Â[i][j]).element
    let e {m : ℕ} (v : Vector Rq m) (i : Fin m) := v[i].element
    e ((MatrixVectorNTT Â (v.map NTT)).map NTTinv) = A.mulVec (e v) ∧
      e ((ScalarVectorNTT (NTT c) (v.map NTT)).map NTTinv) = c.element • e v := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := NTT_isomorphism
  refine ⟨funext fun i => Φ.injective ?_, funext fun i => Φ.injective ?_⟩ <;>
    simp [← hΦ', hΦ, Tq.element_ring, element_MatrixVectorNTT, Matrix.mulVec, dotProduct]

/-- The product of `a` and `b` in `R`, where `X^256 = -1`. -/
def R.mul (a b : R) : R := .ofFn fun k => ∑ i : Fin 256, a[i] * if i ≤ k then b[k - i] else -b[k - i]

/-- The cast from `R` to `R_q` respects sums and products. -/
theorem R.element_cast (a b : R) : (a + b).cast = a.cast + b.cast ∧
    (a.mul b).cast.element = a.cast.element * b.cast.element := by
  refine ⟨Vector.ext fun i hi => residue_bijective.1 (by simp [R.cast]), (NTT_mul ..).2 (Tq.element_bijective.1 ?_)⟩
  funext t
  have := root_pow t
  rw [(Tq.element_ring ..).2.1, Pi.mul_apply, Tq.element, Tq.element, Tq.element, NTT_eval, NTT_eval, NTT_eval]
  simp only [poly, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, R.cast, R.mul, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, residue_mod]
  generalize root t = x at *
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addRight, show j + i - i = j by ext; simp only [Fin.val_sub, Fin.val_add]; omega]
  simp only [Fin.le_def, Fin.val_add]
  split
  · simp only [show (j.val + i.val) % 256 = j + i by omega, pow_add]; ring
  · have e : x ^ i.val * x ^ j.val = x ^ 256 * x ^ ((j.val + i.val) % 256) := by
      rw [← pow_add, ← pow_add]; exact congrArg _ (by omega)
    linear_combination (-(a[i.val] : ZMod q) * b[j.val]) * e - a[i.val] * b[j.val] * x ^ ((j.val + i.val) % 256) * this

/-- The size of a product of polynomials with small coefficients, as it is computed in Algorithm 7. -/
theorem norm_mul (c s : R) :
    ‖NTTinv (MultiplyNTT (NTT c.cast) (NTT s.cast))‖∞ ≤ (∑ i : Fin 256, c[i].natAbs) * ‖s‖∞ := by
  rw [← (NTT_mul ..).1 (R.element_cast c s).2, NTTinv_NTT, norm_le_iff]
  intro k
  simp only [R.cast, R.mul, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
  refine (norm_mod_le _).trans ((Int.natAbs_sum_le ..).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Int.natAbs_mul]
  refine Nat.mul_le_mul_left _ ?_
  have := le_norm s (k - i)
  split <;> simpa [norm_int] using this

attribute [local irreducible] NTT NTTinv in
/-- 6.3: if `A s₁ + s₂ = t₁ + t₀`, then `A (y + c s₁) - c t₁ = A y - c s₂ + c t₀`. -/
theorem approx_eq {k ℓ : ℕ} (Â : Vector (Vector Tq ℓ) k) (s₁ y : Vector Rq ℓ) (s₂ t₀ t₁ : Vector Rq k) (c : Rq)
    (h : (MatrixVectorNTT Â (s₁.map NTT)).map NTTinv + s₂ = t₁ + t₀) :
    (MatrixVectorNTT Â ((y + (ScalarVectorNTT (NTT c) (s₁.map NTT)).map NTTinv).map NTT) -
      ScalarVectorNTT (NTT c) (t₁.map NTT)).map NTTinv =
    (MatrixVectorNTT Â (y.map NTT)).map NTTinv - (ScalarVectorNTT (NTT c) (s₂.map NTT)).map NTTinv +
      (ScalarVectorNTT (NTT c) (t₀.map NTT)).map NTTinv := by
  have add (a b : Rq) : (NTT (a + b)).element = (NTT a).element + (NTT b).element ∧
      (NTT (a - b)).element = (NTT a).element - (NTT b).element := by
    simp only [← evaluate_element, Rq.element_add, map_add, map_sub, and_self]
  ext1 i hi
  refine Function.LeftInverse.injective NTTinv_NTT (Tq.element_bijective.1 ?_)
  have := congrArg (fun v : Vector Rq k => (NTT v[i]).element) h
  simp only [Vector.getElem_map, Vector.getElem_add, Vector.getElem_sub, add, NTT_NTTinv, Tq.element_ring,
    element_MatrixVectorNTT, getElem_ScalarVectorNTT, Fin.getElem_fin, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (NTT c).element, ← Finset.mul_sum] at this ⊢
  linear_combination (NTT c).element * this

end Standards.Fips204
