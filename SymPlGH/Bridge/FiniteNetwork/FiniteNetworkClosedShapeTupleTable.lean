module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeCornerIncidence

/-!
# A finite tuple table on a closed ordered shape

An enumerated local tuple has an occurrence vertex. The table gives
its label at each ordered port, including irrelevant entries at other
vertices so every BLP coefficient is a total finite function. The
loop condition applies only to tuples belonging to the common end
vertex. The physical wire enumeration and endpoint ports are derived
from the closed shape's checked pairing and port tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Diagram

variable {n labels : ℕ}

/-- The ordered port occupied by one oriented end of a physical wire.
`false` is the lower-numbered pairing representative and `true` its
mate. -/
def closedShapeWireEndPort
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (wire : Fin code.pairingWireList.length)
    (endSide : Bool) : code.OrderedPort :=
  code.closedPortOfFlag hwell hclosed
    (code.pairingWireFlagOfDart (wire, endSide))

/-- Supplied finite tuple domains and label data on a closed numeric
network. `portLabel vertex port tuple` is consulted only when `tuple`
belongs to `vertex`; other entries merely make the finite BLP table
total. For a self-loop, a tuple at its common end has matching labels
at the two incident ports. -/
structure FiniteNetworkClosedShapeTupleTable
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (n labels : ℕ) where
  tupleOccurrence : Fin n → Fin code.vertexCount
  portLabel : (vertex : Fin code.vertexCount) →
    Fin (code.arity vertex) → Fin n → Fin labels
  loopLabel : ∀ wire : Fin code.pairingWireList.length,
    ∀ tuple : Fin n,
      (closedShapeWireEndPort code hwell hclosed wire false).1 =
        (closedShapeWireEndPort code hwell hclosed wire true).1 →
      tupleOccurrence tuple =
        (closedShapeWireEndPort code hwell hclosed wire false).1 →
      portLabel
          (closedShapeWireEndPort code hwell hclosed wire false).1
          (closedShapeWireEndPort code hwell hclosed wire false).2
          tuple =
        portLabel
          (closedShapeWireEndPort code hwell hclosed wire true).1
          (closedShapeWireEndPort code hwell hclosed wire true).2
          tuple

namespace FiniteNetworkClosedShapeTupleTable

variable {code : ShapeCode} {hwell : code.WellFormed}
variable {hclosed : code.boundaryCount = 0}
variable (T : FiniteNetworkClosedShapeTupleTable
  code hwell hclosed n labels)

/-- The finite BLP induced by the concrete wire ends and the supplied
tuple table. -/
def basicLP : FiniteNetworkBasicLP code.vertexCount
    code.pairingWireList.length n labels where
  occurrence := T.tupleOccurrence
  positiveEnd := fun wire =>
    (closedShapeWireEndPort code hwell hclosed wire false).1
  negativeEnd := fun wire =>
    (closedShapeWireEndPort code hwell hclosed wire true).1
  positiveLabel := fun wire tuple =>
    T.portLabel
      (closedShapeWireEndPort code hwell hclosed wire false).1
      (closedShapeWireEndPort code hwell hclosed wire false).2 tuple
  negativeLabel := fun wire tuple =>
    T.portLabel
      (closedShapeWireEndPort code hwell hclosed wire true).1
      (closedShapeWireEndPort code hwell hclosed wire true).2 tuple
  loopConsistent := by
    intro wire tuple hend htuple
    exact T.loopLabel wire tuple hend htuple

/-- The BLP's ordered positive and negative ends are exactly the two
physical port lookups of the source shape. -/
theorem basicLP_endOccurrence_port
    (wire : Fin code.pairingWireList.length) (endSide : Bool) :
    T.basicLP.endOccurrence wire endSide =
      (closedShapeWireEndPort code hwell hclosed wire endSide).1 := by
  cases endSide <;> rfl

/-- The source-to-BLP end/port equation needed for the concrete
face-corner involution follows from the constructor. -/
theorem closed_shape_data :
    FiniteNetworkClosedShapeData code hwell hclosed T.basicLP where
  endOccurrence_port := T.basicLP_endOccurrence_port

/-- The exact corner incidence of the constructed finite BLP. -/
noncomputable def cornerIncidence :
    FiniteNetworkCornerIncidence T.basicLP code.flag_count :=
  T.closed_shape_data.cornerIncidence

end FiniteNetworkClosedShapeTupleTable

end SymPlGH.Bridge
