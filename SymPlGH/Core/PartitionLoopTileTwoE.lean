module

public import SymPlGH.Core.NormalizedPartitionProjector

/-!
# The two-active-edge partition-loop vertex

One local step in the partition-projector loop extraction has two
`E` edges and one normalized block-projector edge incident to a
summed state. Block support lets the projector be moved past the
summation. Idempotence then contracts the two `E` edges to one `E`.
This is a finite tensor identity, independent of a planar tile writer
or actual-gadget availability.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped BigOperators

variable {K D B : Type*} [Field K] [Fintype D]
    [DecidableEq B]

/-- Matrix entries vanish between different blocks. -/
def IsPartitionBlockDiagonal (blockOf : D → B)
    (E : Matrix D D K) : Prop :=
  ∀ a b, blockOf a ≠ blockOf b → E a b = 0

end SymPlGH.Core
