module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeOp

/-!
# The unshaded bigon on records: the root crossing of the visit (Theorem 14.10)

The merge reads the root crossing of the visit off the record (`Record.mgRoot`): when the visit reached the vertex of
`i`, the crossing at the root of its tree; otherwise none. Whether the visit reached the vertex is passed to the merge:
a tree that is one crossing on the corner of the deleted `P` reads either as the crossing of `P` or as the root
crossing above the bare `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The crossing at the root of a tree, when there is one. -/
def RTree.rootCross? : RTree → Option (ℕ × ℕ × Bool)
  | .crossing κ p inv _ => some (κ, p, inv)
  | _ => none

namespace Record

variable (r : Record) (i : ℕ)

/-- **The root crossing of the visit** at the vertex of `i`: the crossing at the root of its tree when the visit
reached the vertex (`vis`), none otherwise. -/
def mgRoot (vis : Bool) : Option (ℕ × ℕ × Bool) := if vis then (r.mgTreeX i).rootCross? else none

end Record

end SymPlGH.Paper.Section14Record
