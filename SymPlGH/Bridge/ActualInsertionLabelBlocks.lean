module

public import SymPlGH.Bridge.ActualInsertionLabelProvenance
public import SymPlGH.Bridge.ActualInsertionGadgetVertexProvenance

/-!
# Ordered label blocks of a physical insertion

The literal insertion removes one host vertex and appends the gadget
vertices.  This theorem records the complete output label row in that
order.  It is useful for comparing two physical printers whose output
shapes are paired by an order-preserving isomorphism rather than equal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- The output label at every numbered vertex is either the label of
the corresponding surviving host vertex or that of the appended gadget
vertex.  This covers both blocks and includes nullary vertices. -/
theorem insertOrientedDependent_labelBlocks
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    (fun vertex : Fin
      ((input.host.shape.vertexCount - 1) +
        input.gadget.shape.vertexCount) =>
      (LabelledCode.insertOrientedDependent input).signatureCode
        (Fin.cast (insertOrientedDependent_vertexCount input).symm vertex)) =
    Fin.addCases
      (fun survivor : Fin (input.host.shape.vertexCount - 1) =>
        input.host.signatureCode
          ((input.host.shape.survivingVertexEquiv input.removed).symm
            survivor).val)
      input.gadget.signatureCode := by
  funext vertex
  refine Fin.addCases (fun survivor => ?_) (fun gadgetVertex => ?_) vertex
  · let old := (input.host.shape.survivingVertexEquiv
      input.removed).symm survivor
    have hlabel := insertedSurvivingHostVertex_label input old
    have hindex :
        Fin.cast (insertOrientedDependent_vertexCount input).symm
          (Fin.castAdd input.gadget.shape.vertexCount survivor) =
        insertedSurvivingHostVertex input old := by
      apply Fin.ext
      simp [insertedSurvivingHostVertex, old]
    simpa only [Fin.addCases_left, hindex] using hlabel
  · have hlabel := insertedGadgetVertex_label input gadgetVertex
    have hindex :
        Fin.cast (insertOrientedDependent_vertexCount input).symm
          (Fin.natAdd (input.host.shape.vertexCount - 1) gadgetVertex) =
        insertedGadgetVertex input gadgetVertex := rfl
    simpa only [Fin.addCases_right, hindex] using hlabel

end SymPlGH.Bridge
