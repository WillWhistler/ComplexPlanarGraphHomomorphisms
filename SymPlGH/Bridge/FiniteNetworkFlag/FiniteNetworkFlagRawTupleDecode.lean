module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagPhysicalPacketBudget

/-!
# Decode physical reduced-domain tuple rows

A physical flag-LP input carries one `(vertex, ordered labels)` row per
admissible local tuple. Bounds on vertex indices, row arities and label
indices turn those words into a finite tuple table on the encoded closed
shape. The loop condition is kept explicit: it is the exact equality of
the two entries at a self-loop's ports. This module establishes semantic
decoding; a TM2 validity checker and packet printer have separate costs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Diagram

/-- The physical row indexed by one reduced-domain tuple. -/
def finiteNetworkFlagRawTuple
    (input : FiniteNetworkFlagRawInput)
    (tuple : Fin input.2.2.length) : ℕ × List ℕ :=
  input.2.2.get tuple

/-- Source-visible bounds sufficient to read each raw row as a typed
local tuple. The shape and its port rotation are also checked here. -/
structure FiniteNetworkFlagRawBase
    (input : FiniteNetworkFlagRawInput) : Prop where
  shapeWell : input.1.WellFormed
  closed : input.1.boundaryCount = 0
  labelNonempty : 0 < input.2.1.length
  vertex_bound : ∀ tuple : Fin input.2.2.length,
    (finiteNetworkFlagRawTuple input tuple).1 < input.1.vertexCount
  rowArity : ∀ tuple : Fin input.2.2.length,
    (finiteNetworkFlagRawTuple input tuple).2.length =
      input.1.arity
        ⟨(finiteNetworkFlagRawTuple input tuple).1,
          vertex_bound tuple⟩
  labelBound : ∀ tuple : Fin input.2.2.length,
    ∀ label ∈ (finiteNetworkFlagRawTuple input tuple).2,
      label < input.2.1.length

namespace FiniteNetworkFlagRawBase

variable {input : FiniteNetworkFlagRawInput}
variable (B : FiniteNetworkFlagRawBase input)

/-- The occurrence vertex named by a physical tuple row. -/
def occurrence (tuple : Fin input.2.2.length) :
    Fin input.1.vertexCount :=
  ⟨(finiteNetworkFlagRawTuple input tuple).1, B.vertex_bound tuple⟩

/-- The decoded occurrence of a tuple is its raw occurrence. -/
@[simp] theorem occurrence_val
    (tuple : Fin input.2.2.length) :
    (B.occurrence tuple).val =
      (finiteNetworkFlagRawTuple input tuple).1 := rfl

/-- The row's label at one actual ordered port of its occurrence. -/
def localLabel (tuple : Fin input.2.2.length)
    (port : Fin (input.1.arity (B.occurrence tuple))) :
    Fin input.2.1.length := by
  let position : Fin (finiteNetworkFlagRawTuple input tuple).2.length :=
    Fin.cast (B.rowArity tuple).symm port
  refine ⟨(finiteNetworkFlagRawTuple input tuple).2.get position, ?_⟩
  exact B.labelBound tuple _ (List.get_mem _ _)

/-- The decoded local label of a tuple at a port is its raw label there. -/
@[simp] theorem localLabel_val
    (tuple : Fin input.2.2.length)
    (port : Fin (input.1.arity (B.occurrence tuple))) :
    (B.localLabel tuple port).val =
      (finiteNetworkFlagRawTuple input tuple).2.get
        (Fin.cast (B.rowArity tuple).symm port) := rfl

/-- Totalize the local row for the BLP interface. A tuple is used
only at its own occurrence; other vertices receive label zero. -/
def portLabel (vertex : Fin input.1.vertexCount)
    (port : Fin (input.1.arity vertex))
    (tuple : Fin input.2.2.length) :
    Fin input.2.1.length :=
  if h : vertex = B.occurrence tuple then
    B.localLabel tuple (Fin.cast (congrArg input.1.arity h) port)
  else ⟨0, B.labelNonempty⟩

/-- The port label of a tuple at its own occurrence is its local label. -/
@[simp] theorem portLabel_at_occurrence
    (tuple : Fin input.2.2.length)
    (port : Fin (input.1.arity (B.occurrence tuple))) :
    B.portLabel (B.occurrence tuple) port tuple =
      B.localLabel tuple port := by
  simp [portLabel]

/-- At its named occurrence, the decoded label is the literal
zero-based entry in the source row. -/
theorem portLabel_val_at_occurrence
    (vertex : Fin input.1.vertexCount)
    (port : Fin (input.1.arity vertex))
    (tuple : Fin input.2.2.length)
    (hvertex : vertex = B.occurrence tuple) :
    (B.portLabel vertex port tuple).val =
      ((finiteNetworkFlagRawTuple input tuple).2[port.val]?).getD 0 := by
  subst vertex
  have hindex : port.val <
      (finiteNetworkFlagRawTuple input tuple).2.length := by
    rw [B.rowArity tuple]
    exact port.isLt
  simp [B.portLabel_at_occurrence,
    Fin.cast, List.getElem?_eq_getElem hindex]

/-- A direct check on the physical row's two zero-based list positions
at every self-loop. The option lookups also make malformed positions
visible; the row-arity bounds below show they are present. -/
def RawLoopConsistent : Prop :=
  ∀ wire : Fin input.1.pairingWireList.length,
    ∀ tuple : Fin input.2.2.length,
      (closedShapeWireEndPort input.1 B.shapeWell B.closed
        wire false).1 =
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire true).1 →
      (finiteNetworkFlagRawTuple input tuple).1 =
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire false).1.val →
      (finiteNetworkFlagRawTuple input tuple).2[
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire false).2.val]? =
        (finiteNetworkFlagRawTuple input tuple).2[
          (closedShapeWireEndPort input.1 B.shapeWell B.closed
            wire true).2.val]?

/-- The only additional local condition for the raw row table is
equality of labels at the two ports of a self-loop. This statement
uses the decoded physical entries and can be checked rowwise. -/
def LoopConsistent : Prop :=
  ∀ wire : Fin input.1.pairingWireList.length,
    ∀ tuple : Fin input.2.2.length,
      (closedShapeWireEndPort input.1 B.shapeWell B.closed
        wire false).1 =
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire true).1 →
      B.occurrence tuple =
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire false).1 →
      B.portLabel
          (closedShapeWireEndPort input.1 B.shapeWell B.closed
            wire false).1
          (closedShapeWireEndPort input.1 B.shapeWell B.closed
            wire false).2 tuple =
        B.portLabel
          (closedShapeWireEndPort input.1 B.shapeWell B.closed
            wire true).1
          (closedShapeWireEndPort input.1 B.shapeWell B.closed
            wire true).2 tuple

/-- Equality of the literal entries in every raw self-loop row
supplies the typed tuple-table loop condition. -/
theorem loopConsistent_of_raw
    (hraw : B.RawLoopConsistent) : B.LoopConsistent := by
  intro wire tuple hsame hocc
  have hrow : (finiteNetworkFlagRawTuple input tuple).1 =
      (closedShapeWireEndPort input.1 B.shapeWell B.closed
        wire false).1.val := by
    simpa only [B.occurrence_val] using congrArg Fin.val hocc
  have hphysical := hraw wire tuple hsame hrow
  have hleft := B.portLabel_val_at_occurrence
    (closedShapeWireEndPort input.1 B.shapeWell B.closed
      wire false).1
    (closedShapeWireEndPort input.1 B.shapeWell B.closed
      wire false).2 tuple hocc.symm
  have hright := B.portLabel_val_at_occurrence
    (closedShapeWireEndPort input.1 B.shapeWell B.closed
      wire true).1
    (closedShapeWireEndPort input.1 B.shapeWell B.closed
      wire true).2 tuple
      (hsame.symm.trans hocc.symm)
  apply Fin.ext
  calc
    (B.portLabel
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire false).1
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire false).2 tuple).val =
      ((finiteNetworkFlagRawTuple input tuple).2[
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire false).2.val]?).getD 0 := hleft
    _ = ((finiteNetworkFlagRawTuple input tuple).2[
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire true).2.val]?).getD 0 := congrArg (·.getD 0) hphysical
    _ = (B.portLabel
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire true).1
        (closedShapeWireEndPort input.1 B.shapeWell B.closed
          wire true).2 tuple).val := hright.symm

/-- The decoded raw input supplies the exact finite BLP tuple-table
interface used by the closed-shape cup solver. -/
def tupleTable (hloop : B.LoopConsistent) :
    FiniteNetworkClosedShapeTupleTable input.1 B.shapeWell B.closed
      input.2.2.length input.2.1.length where
  tupleOccurrence := B.occurrence
  portLabel := B.portLabel
  loopLabel := hloop

/-- The tuple table records the decoded occurrence. -/
@[simp] theorem tupleTable_occurrence
    (hloop : B.LoopConsistent)
    (tuple : Fin input.2.2.length) :
    (B.tupleTable hloop).tupleOccurrence tuple =
      B.occurrence tuple := rfl

/-- The tuple table records the decoded local labels. -/
@[simp] theorem tupleTable_localLabel
    (hloop : B.LoopConsistent)
    (tuple : Fin input.2.2.length)
    (port : Fin (input.1.arity (B.occurrence tuple))) :
    (B.tupleTable hloop).portLabel
        (B.occurrence tuple) port tuple =
      B.localLabel tuple port :=
  B.portLabel_at_occurrence tuple port

end FiniteNetworkFlagRawBase

/-- A checked raw flag-LP word: the shape, local rows and literal
self-loop labels satisfy precisely the decoding conditions. -/
structure FiniteNetworkFlagRawValid
    (input : FiniteNetworkFlagRawInput) : Prop where
  base : FiniteNetworkFlagRawBase input
  rawLoop : base.RawLoopConsistent

namespace FiniteNetworkFlagRawValid

variable {input : FiniteNetworkFlagRawInput}
variable (V : FiniteNetworkFlagRawValid input)

/-- The finite closed-shape tuple table read from the checked physical
word, with no extra semantic occurrence or label data. -/
def tupleTable :
    FiniteNetworkClosedShapeTupleTable input.1
      V.base.shapeWell V.base.closed
      input.2.2.length input.2.1.length :=
  V.base.tupleTable (V.base.loopConsistent_of_raw V.rawLoop)

/-- The decoded tuple table assigns each tuple row its recorded occurrence. -/
@[simp] theorem tupleTable_occurrence_val
    (tuple : Fin input.2.2.length) :
    (V.tupleTable.tupleOccurrence tuple).val =
      (finiteNetworkFlagRawTuple input tuple).1 := rfl

end FiniteNetworkFlagRawValid

end SymPlGH.Bridge
