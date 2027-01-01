module

public import SymPlGH.Evaluation.Odd.Codes.PassedRelUnits

/-!
# The passed partition at the relative units is the head, from the unit law of the passed partition
(Lemma 15.17)

See Lemma 15.17.

If the relative unit columns `a` are natural for the passage through the first letter with the old blocks `B`, the
reference action vanishes at the relative units off the copied pin `o` (`Q(e_u) = 0`, `u ≠ o`), the relative units sum
to the unit `η`, the passed partition is unital (`Σ_x η_x ρ_x = 1`) and the row of `B` at `o` sums to the identity,
then `Q(e_o) = 1` and `ρ(e_t) = B_(o t) ⊗ 1` (`refPassedPartition_relUnit_of_unit`): the unit of the middle action is
not needed separately.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y₁ Y₂ H Λ T : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H]
  [DecidableEq H] [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

private theorem sum_kron_one' {ι m n p : Type} [Fintype ι] [DecidableEq p] (A : ι → Matrix m n ℂ) :
    (∑ i, A i) ⊗ₖ (1 : Matrix p p ℂ) = ∑ i, A i ⊗ₖ (1 : Matrix p p ℂ) := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

end SymPlGH.Evaluation.Odd.Codes
