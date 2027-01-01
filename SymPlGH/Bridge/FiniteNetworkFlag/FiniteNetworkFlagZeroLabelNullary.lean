module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode

/-!
# Zero-label raw tables with only nullary vertices

A zero label alphabet can still support nonempty local tuple tables
when every vertex is nullary. There is no port to label, so the finite
BLP table does not require a default label. This case is separate from
the positive-label raw decoder and the empty-tuple branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- The source-side resources for a zero-label nullary table. Its tuple
rows may be nonempty; each row names an existing occurrence vertex. -/
structure FiniteNetworkFlagZeroLabelNullary
    (input : FiniteNetworkFlagRawInput) : Prop where
  shapeWell : input.1.WellFormed
  closed : input.1.boundaryCount = 0
  noLabels : input.2.1.length = 0
  zeroArity : ∀ vertex : Fin input.1.vertexCount,
    input.1.arity vertex = 0
  vertex_bound : ∀ tuple : Fin input.2.2.length,
    (finiteNetworkFlagRawTuple input tuple).1 < input.1.vertexCount
  emptyRows : ∀ tuple : Fin input.2.2.length,
    (finiteNetworkFlagRawTuple input tuple).2 = []

namespace FiniteNetworkFlagZeroLabelNullary

variable {input : FiniteNetworkFlagRawInput}
variable (Z : FiniteNetworkFlagZeroLabelNullary input)

/-- There is no actual ordered port on a nullary vertex. -/
theorem no_port (Z : FiniteNetworkFlagZeroLabelNullary input)
    (vertex : Fin input.1.vertexCount)
    (port : Fin (input.1.arity vertex)) : False := by
  have h := port.isLt
  have hzero := Z.zeroArity vertex
  omega

/-- Decode the physical occurrence rows into a finite BLP tuple table
without inventing a label in the empty alphabet. -/
def tupleTable :
    FiniteNetworkClosedShapeTupleTable input.1
      Z.shapeWell Z.closed input.2.2.length input.2.1.length where
  tupleOccurrence := fun tuple =>
    ⟨(finiteNetworkFlagRawTuple input tuple).1,
      Z.vertex_bound tuple⟩
  portLabel := fun vertex port _ => (Z.no_port vertex port).elim
  loopLabel := by
    intro wire tuple _ _
    exact (Z.no_port
      (closedShapeWireEndPort input.1 Z.shapeWell Z.closed
        wire false).1
      (closedShapeWireEndPort input.1 Z.shapeWell Z.closed
        wire false).2).elim

/-- The zero-label tuple table assigns each tuple row its recorded occurrence. -/
@[simp] theorem tupleTable_occurrence_val
    (tuple : Fin input.2.2.length) :
    (Z.tupleTable.tupleOccurrence tuple).val =
      (finiteNetworkFlagRawTuple input tuple).1 := rfl

end FiniteNetworkFlagZeroLabelNullary

end SymPlGH.Bridge
