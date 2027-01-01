module

public import SymPlGH.Core.SplitMatrixBlockRepresentation
public import SymPlGH.Core.Physical.PhysicalRegularSplitMetric
public import SymPlGH.Core.BalancedCarrierMultiplication

/-!
# Normalized matrix units of a regular reference sector

The physical pairing on a simple block has its matrix size
as the trace weight. Dividing its matrix units by the positive
square root of that size gives the actual orthonormal columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {H : Type*} [Fintype H] {r : ℕ}
variable (d : Fin r → ℕ) (P : Matrix H H ℂ)
variable (point : SplitMatrixProduct d ≃ₗ[ℂ] frobeniusSupportedPoints P)
variable (a : Fin r)

local notation "I" => Fin (d a)
local notation "scale" => balancedCopyScale (d a)
local notation "unit[" i "," j "]" => blockMatrixUnit d a i j

/-- The weighted trace pairs two units of one simple block
with the matrix size when their row and column indices agree. -/
theorem blockMatrixUnit_weightedPairing (i j u v : I) :
    ∑ c, (d c : ℂ) * (((unit[i,j]) c)ᴴ * (unit[u,v]) c).trace =
      if (i,j) = (u,v) then (d a : ℂ) else 0 := by
  rw [Finset.sum_eq_single a]
  · simp only [blockMatrixUnit,Pi.single_eq_same,Matrix.conjTranspose_single,star_one]
    by_cases left : i = u
    · subst u
      rw [Matrix.single_mul_single_same,mul_one]
      by_cases right : j=v
      · subst v
        rw [Matrix.trace_single_eq_same,mul_one,ite_eq_left rfl]
      · rw [Matrix.trace_single_eq_of_ne _ _ _ right,mul_zero,ite_eq_right (by simpa using right)]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ left _]
      simp [left]
  · intro c _ off
    rw [blockMatrixUnit,Pi.single_eq_of_ne off,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero,mul_zero]
  · simp

end SymPlGH.CopyPartition
