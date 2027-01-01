module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeTupleTable
public import SymPlGH.Bridge.Rational.RationalNetworkFlagCupSolverFinite

/-!
# Cup LP answer for a closed encoded shape with tuple data

The checked shape pairing and rotation construct the flag complex.
A supplied finite tuple table constructs the BLP. The canonical
triangle-packet machine then has exact native cup-null BLP semantics.
The packet construction is semantic here; a source-paid compiler from
the physical shape and tuple table is a separate interface.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH.Core SymPlGH.Diagram
open scoped Classical

variable {n labels : ℕ}
variable {code : ShapeCode} {hwell : code.WellFormed}
variable {hclosed : code.boundaryCount = 0}

/-- The canonical physical cup packet of the finite BLP constructed
from one closed shape and its supplied tuple table. -/
noncomputable def FiniteNetworkClosedShapeTupleTable.cupInput
    (T : FiniteNetworkClosedShapeTupleTable
      code hwell hclosed n labels) :=
  finiteNetworkFlagCupInput T.basicLP T.cornerIncidence

end SymPlGH.Bridge
