module

public import SymPlGH.Core.SplitMatrixBlockEmbedding
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Labelling the blocks of a split matrix algebra

Each member of a central idempotent partition of unity is the
identity on some of the simple blocks. Exactly one label is
the identity on each nonzero block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {r : ℕ} (d : Fin r → ℕ)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The unit of one split block. -/
def splitMatrixBlockId (a : Fin r) : SplitMatrixProduct d := Pi.single a 1

/-- The units of all simple blocks sum to the algebra unit. -/
theorem splitMatrixBlockId_sum : (∑ a : Fin r, splitMatrixBlockId d a) = 1 := by
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp [splitMatrixBlockId]
  · intro a _ off
    simp [splitMatrixBlockId, Pi.single_eq_of_ne (Ne.symm off)]
  · simp

end SymPlGH.CopyPartition
