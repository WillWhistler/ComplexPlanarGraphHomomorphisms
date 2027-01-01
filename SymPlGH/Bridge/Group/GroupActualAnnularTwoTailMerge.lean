module

public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductFoldTable
public import SymPlGH.Bridge.Group.GroupActualPartialPassageRecordRotation

/-!
# Annular merge of two actual one-tail tensors

Rotate the second tensor to expose its physical tail beside the first
tail. A cyclic change of outer cut makes the two tails the rightmost
ports for one actual group-product box. The final cut restores the two
host intervals around the surviving tail.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- A literal actual one-tail tensor with a nonempty contiguous host
interval. The positive-width condition supplies the planar predecessor
for every pairwise product merge. -/
structure AnnularOneTailLift (palette : Palette F d) where
  host_width : ℕ
  hostWidth_pos : 0 < host_width
  boundary : PaletteFormalBoundary palette
    (fun _ : Fin (host_width+1) => true)

/-- One actual one-tail lift together with a fixed host assignment. -/
structure AnnularAssignedLift (palette : Palette F d) where
  lift : AnnularOneTailLift palette
  host : Fin lift.host_width → Domain d

end SymPlGH.Bridge
