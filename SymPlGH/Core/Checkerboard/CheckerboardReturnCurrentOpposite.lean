module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import SymPlGH.Core.CarrierPassageTensorBlocks
/-!
# The opposite square in the occupied current

The two current charts read row and column multiplication by a
physical basis projection. Their overlap transports the opposite
support of the whole return to an equality in the current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X M : Type*} [Fintype C] [DecidableEq C] [Fintype M]

/-- Read the left physical colour by row multiplication. -/
def checkerboardCurrentLeftChart (scale : ℂ) (J : Matrix (C × C) M ℂ) :
    Matrix (C × C) (C × M) ℂ :=
  scale • Matrix.of fun (d, e) (c, m) => if c = d then J (d, e) m else 0

/-- Read the right physical colour by column multiplication. -/
def checkerboardCurrentRightChart (scale : ℂ) (J : Matrix (C × C) M ℂ) :
    Matrix (C × C) (M × C) ℂ :=
  scale • Matrix.of fun (d, e) (m, c) => if c = e then J (d, e) m else 0

/-- The left current chart sends `v` to the vector whose `(d, e)` entry is `scale` times the `(d,
    e)` entry of `J` applied to `v (d, ·)`. -/
theorem checkerboardCurrentLeftChart_read (scale : ℂ) (J : Matrix (C × C) M ℂ)
    (v : C × M → ℂ) (d e : C) :
    (checkerboardCurrentLeftChart scale J *ᵥ v) (d, e) =
      scale * (J *ᵥ (fun m => v (d, m))) (d, e) := by
  rw [checkerboardCurrentLeftChart, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Fintype.sum_prod_type, Matrix.of_apply]
  rw [Finset.sum_eq_single d]
  · simp
  · intro c _ other
    simp [other]
  · simp

/-- The right current chart sends `v` to the vector whose `(d, e)` entry is `scale` times the `(d,
    e)` entry of `J` applied to `v (·, e)`. -/
theorem checkerboardCurrentRightChart_read (scale : ℂ) (J : Matrix (C × C) M ℂ)
    (v : M × C → ℂ) (d e : C) :
    (checkerboardCurrentRightChart scale J *ᵥ v) (d, e) =
      scale * (J *ᵥ (fun m => v (m, e))) (d, e) := by
  rw [checkerboardCurrentRightChart, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Fintype.sum_prod_type, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single e]
  · simp
  · intro c _ other
    simp [other]
  · simp

variable [Fintype X] [DecidableEq X] [DecidableEq M]

end SymPlGH.CopyPartition
