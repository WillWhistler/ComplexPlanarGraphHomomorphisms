module

public import SymPlGH.Core.OpenReferenceCarrierWord

/-!
# Support of the passage through a live carrier pair

The intermediate base projection is absorbed at the next
crossing. The two inverse crossings therefore cancel with
the same support on the last base factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {F U X Y : Type*} [Field F] [Fintype U] [DecidableEq U]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "Id[" A "]" => (1 : Matrix A A F)

/-- The last carrier is a spectator for composition on the
first pair. -/
theorem referenceTrailingIdentity_mul
    {A B C D E G : Type*} [Fintype C] [Fintype D]
    (M : Matrix (A × B) (C × D) F) (N : Matrix (C × D) (E × G) F) :
    referenceTrailingIdentity M Y * referenceTrailingIdentity N Y =
      referenceTrailingIdentity (M * N) Y := by
  rw [referenceTrailingIdentity, referenceTrailingIdentity, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

end SymPlGH.CopyPartition
