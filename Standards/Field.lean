import Standards.Basic

/-!
# Prime fields

`GF p` is the ring of integers modulo `p`. That it is a field when `p` is prime, with the operations
below, is proved in `Theorems.Field`. A number written in `GF p` is reduced modulo `p`.
-/
namespace Standards

/-- `x ∘ x ∘ … ∘ x` with `k` operands, for an associative operation with the identity `e`. It serves for
powers and for multiples of points, and halves `k` so that it runs for large `k`. -/
def iterate {α : Type} (op : α → α → α) (e x : α) (k : Nat) : α :=
  if k = 0 then e else
    let y := iterate op e x (k / 2)
    if k % 2 = 0 then op y y else op (op y y) x
termination_by k
decreasing_by omega

def GF (p : Nat) := Fin p

namespace GF
variable {p : Nat}

/-- The least nonnegative integer that represents `x`. -/
def val (x : GF p) : Nat := Fin.val x

/-- `val` in `n` bytes, which must be enough for every element. -/
def bytesLE (n : Nat) (x : GF p) (h : p ≤ 2 ^ (8 * n) := by decide +kernel) : Vector Byte n :=
  Standards.bytesLE (.ofNatLT x.val (Nat.lt_of_lt_of_le (Fin.isLt x) h))

variable [NeZero p]

/-- The class of `n` modulo `p`. -/
def ofNat (p : Nat) [NeZero p] (n : Nat) : GF p := Fin.ofNat p n

/-- The element that `n` represents, if `n < p`. -/
def ofNat? (p : Nat) (n : Nat) : Option (GF p) := if h : n < p then some ⟨n, h⟩ else none

/-- All elements, in the order of their representatives. -/
def elements (p : Nat) : List (GF p) := List.finRange p

instance : DecidableEq (GF p) := instDecidableEqFin p
instance {n : Nat} : OfNat (GF p) n := ⟨ofNat p n⟩
instance : Add (GF p) := ⟨Fin.add⟩
instance : Sub (GF p) := ⟨Fin.sub⟩
instance : Mul (GF p) := ⟨Fin.mul⟩
instance : Neg (GF p) := ⟨fun x => 0 - x⟩
instance : Pow (GF p) Nat := ⟨iterate (· * ·) 1⟩

/-- For a prime `p > 2` this is the inverse of every `x` but `0`, and `0⁻¹ = 0`. -/
instance : Inv (GF p) := ⟨fun x => x ^ (p - 2)⟩
instance : Div (GF p) := ⟨fun x y => x * y⁻¹⟩

end GF

/-- `x ^ k mod n`, computed without forming `x ^ k`. -/
def powMod (x k n : Nat) [NeZero n] : Nat := (GF.ofNat n x ^ k).val

/-- `p` is a prime number. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1

end Standards
