module

public import SymPlGH.Core.Physical.PhysicalRegularFrobenius
public import SymPlGH.Core.FrobeniusRegularPointRepresentation
public import SymPlGH.Core.HermitianProjectionCoordinates

/-!
# A split matrix model for the physical regular algebra

The regular product of the supported cable has a faithful
representation in orthonormal coordinates on the actual
distinct-tuple summand. Its unit, point multiplication, and
inner product can all be read by evaluating the represented
operators at the physical COPY unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "X" => (Fin (n + 2) → C)
local notation "I" => (1 : Matrix X X ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural

/-- The physical product has its values in the projected summand. -/
theorem physicalRegularProduct_outputSupport : P * m = m := by
  let Q : Matrix X X ℂ := P
  let mul : Matrix X (X × X) ℂ := (physicalCableCopy (n := n) R square braid)ᴴ
  have idem : Q * Q = Q := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  change Q * (Q * mul) = Q * mul
  rw [← Matrix.mul_assoc, idem]

/-- The first input can be projected independently. -/
theorem physicalRegularProduct_leftInputSupport : m * (P ⊗ₖ I) = m := by
  have keep := physicalRegularProduct_supported (n := n) R square braid self fix natural
  have idem : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  calc
    _ = (m * (P ⊗ₖ P)) * (P ⊗ₖ I) := by rw [keep]
    _ = _ := by rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, idem, Matrix.mul_one, keep]

/-- The second input can be projected independently. -/
theorem physicalRegularProduct_rightInputSupport : m * (I ⊗ₖ P) = m := by
  have keep := physicalRegularProduct_supported (n := n) R square braid self fix natural
  have idem : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  calc
    _ = (m * (P ⊗ₖ P)) * (I ⊗ₖ P) := by rw [keep]
    _ = _ := by rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, idem, Matrix.mul_one, keep]

/-- The physical COPY unit belongs to the regular summand. -/
theorem physicalRegularProductUnit_supported : P * η = η := by
  let Q : Matrix X X ℂ := P
  let e : Matrix X Unit ℂ := Matrix.of (fun _ _ => 1)
  have idem : Q * Q = Q := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  change Q * (Q * e) = Q * e
  rw [← Matrix.mul_assoc, idem]

variable {d : ℕ}

end SymPlGH.CopyPartition
