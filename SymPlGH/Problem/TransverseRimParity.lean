module

public import SymPlGH.Problem.Ordered.OrderedEdgeCuts
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.Arc.ArcSweepMeasuredSpanSplit
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import SymPlGH.Source.Numeric.NumericRationalSweptContacts
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Read the side of an original probe from its counted crossings

Starting outside the selected disk, each original transverse contact
reverses the side. An exact crossing row can therefore place the
seed at the other end of the probe by one parity computation.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open scoped Classical

namespace OrderedEdgeCuts

variable {V E : Type} {G : MultiGraph V E} (C : OrderedEdgeCuts E)
  (D : PlaneDrawing G) (e : E) (disk : Plane ≃ₜ Plane)

/-- Calculate the parity of the physically framed contact row. -/
def rationalProbeEndSideProgram :
    Program (List RationalNamedSweepContact) Bool (listBitEncoding rationalNamedSweepContactEncoding) boolBitEncoding :=
  parity.comp (lengthFramedList rationalNamedSweepContactEncoding)

end OrderedEdgeCuts

end PlanarHom.MultiGraph
