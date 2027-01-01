module

public import SymPlGH.Bridge.ActualInsertionVertexProvenance

/-!
# Inserted gadget vertex provenance

The literal oriented insertion retains each gadget vertex after the
surviving host block. The vertex keeps its arity and full palette
label; its physical ports can therefore be compared with the actual
gadget's internal sort certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- The vertex of the inserted code coming from a given vertex of the gadget. -/
noncomputable def insertedGadgetVertex
    {SignatureCode : ℕ → Type}
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      SignatureCode)
    (gadgetVertex : Fin input.gadget.shape.vertexCount) :
    Fin (LabelledCode.insertOrientedDependent input).shape.vertexCount :=
  Fin.cast (insertOrientedDependent_vertexCount input).symm
    (Fin.natAdd (input.host.shape.vertexCount - 1) gadgetVertex)

/-- The label of an inserted gadget vertex is the label it carries in the gadget. -/
theorem insertedGadgetVertex_label
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (gadgetVertex : Fin input.gadget.shape.vertexCount) :
    (LabelledCode.insertOrientedDependent input).signatureCode
        (insertedGadgetVertex input gadgetVertex) =
      input.gadget.signatureCode gadgetVertex := by
  simp [insertedGadgetVertex,
    LabelledCode.insertOrientedDependent,
    LabelledCode.glueInterfaceDependent,
    LabelledCode.prepareOrientedInsertionDependent,
    LabelledCode.preparedOrientedUnionDependent,
    LabelledCode.disjointUnionDependent,
    LabelledCode.reverseBoundaryDependent,
    LabelledCode.exciseDependent,
    LabelledCode.ValidOrientedInsertionInputDependent.hostExcision,
    ShapeCode.exciseVertex_vertexCount,
    Fin.addCases, Fin.cast, Fin.natAdd]
  congr 1

end SymPlGH.Bridge
