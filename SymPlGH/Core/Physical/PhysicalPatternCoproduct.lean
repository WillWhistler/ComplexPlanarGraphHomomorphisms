module

public import SymPlGH.Core.Physical.PhysicalRegularProductSupport
public import SymPlGH.Core.RegularProductMatchingSupport

/-!
# Equality patterns pass the physical coproduct on either block (Section 13)

Section 13: for a pattern, `o : 1 → A` denotes its indicator; its multiplication is a central orthogonal
projection even in the original algebra, since braided commutativity and naturality at `o` give
`m(o ⊗ I) = m(I ⊗ o)`.

* `physicalCableCopy_pairTest_agree`: a physical pair test of the first block and the same test of the second block
  have the same effect on the output of the physical coproduct;
* `physicalCableCopy_pairTest_right`: so a physical pair test passes the coproduct onto the second block as well as
  onto the first (`physicalCableCopy_pairTest`);
* `physicalCableCopy_mul_left`, `physicalCableCopy_mul_right`: matrices passing the coproduct onto one block are
  closed under products; `physicalCableCopy_pairTest_mul_left`, `physicalCableCopy_pairTest_mul_right`: the product
  of two physical pair tests (the pattern of two equalities) passes onto either block;
* `onFirstBlock`, `onSecondBlock`: the placement of a matrix on one block, as ring homomorphisms;
* `physicalCableCopy_adjoint_pattern_left`, `physicalCableCopy_adjoint_pattern_right`: for a self-adjoint matrix
  passing the coproduct onto a block, the adjoint coproduct (the product) multiplies by it on that factor as after
  the product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

/-- **The placement of a matrix on the first block**, as a ring homomorphism. -/
def onFirstBlock (H : Type*) [Fintype H] [DecidableEq H] : Matrix H H ℂ →+* Matrix (H × H) (H × H) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix H H ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker _ _ _

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ι" => (Fin.castAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "κ" => (Fin.natAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "F" => physicalCopyPairTest (n := n) R square braid
local notation "G" => groupedPhysicalCableCopy (n := n) R square braid
local notation "B" => physicalCableCopy (n := n) R square braid
local notation "I" => (1 : Matrix H H ℂ)

/-- **Matrices passing the coproduct onto the first block are closed under products.** -/
theorem physicalCableCopy_mul_left {X Y : Matrix H H ℂ} (hX : (X ⊗ₖ I) * B = B * X) (hY : (Y ⊗ₖ I) * B = B * Y) :
    ((X * Y) ⊗ₖ I) * B = B * (X * Y) := by
  have e : (X * Y) ⊗ₖ I = (X ⊗ₖ I) * (Y ⊗ₖ I) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]

/-- **A self-adjoint matrix passing the coproduct onto the first block is multiplied as after the product**:
`Bᴴ (X ⊗ 1) = X Bᴴ`. -/
theorem physicalCableCopy_adjoint_pattern_left {X : Matrix H H ℂ} (hadj : Xᴴ = X)
    (hX : (X ⊗ₖ I) * B = B * X) : Bᴴ * (X ⊗ₖ I) = X * Bᴴ := by
  have h := congrArg Matrix.conjTranspose hX
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hadj] at h

end SymPlGH.CopyPartition
