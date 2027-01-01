module

public import SymPlGH.Core.OpenReferenceCoring

/-!
# Unit columns in an open reference join

The first completion receives the unit in its second base
factor. The second completion receives the unit in its first
base factor. These placements have different reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {F U X Y : Type*} [Field F] [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "Id[" A "]" => (1 : Matrix A A F)

end SymPlGH.CopyPartition
