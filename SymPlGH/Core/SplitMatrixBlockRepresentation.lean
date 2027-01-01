module

public import SymPlGH.Core.SplitMatrixCentralLabels
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization

/-!
# Multiplicity read from a represented diagonal matrix unit

The trace of every diagonal matrix unit of a fixed block is
the same. Since each such image is idempotent, this trace is
the rank of one chosen diagonal image.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {r : ℕ} (d : Fin r → ℕ)
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The matrix unit `E_{ij}` in block `a` of a product of matrix algebras. -/
def blockMatrixUnit (a : Fin r) (i j : Fin (d a)) : SplitMatrixProduct d :=
  Pi.single a (Matrix.single i j 1)

/-- Block matrix units multiply as matrix units. -/
theorem blockMatrixUnit_mul (a : Fin r) (i j k : Fin (d a)) :
    blockMatrixUnit d a i j * blockMatrixUnit d a j k = blockMatrixUnit d a i k := by
  funext b
  by_cases same : b = a
  · subst b
    simp [blockMatrixUnit, Pi.mul_apply]
  · simp [blockMatrixUnit, Pi.mul_apply, Pi.single_eq_of_ne same]

/-- The diagonal block matrix units sum to the block identity. -/
theorem blockMatrixUnit_sum (a : Fin r) :
    (∑ i, blockMatrixUnit d a i i) = splitMatrixBlockId d a := by
  funext b
  rw [Finset.sum_apply]
  by_cases same : b = a
  · subst b
    simp only [blockMatrixUnit, Pi.single_eq_same, splitMatrixBlockId]
    exact Matrix.sum_single_one
  · simp [blockMatrixUnit, splitMatrixBlockId, Pi.single_eq_of_ne same]

variable (ρ : SplitMatrixProduct d →ₐ[ℂ] Matrix H H ℂ)

end SymPlGH.CopyPartition
