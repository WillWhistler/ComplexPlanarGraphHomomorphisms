module

public import SymPlGH.Bridge.ActualInsertionVertexProvenance

/-!
# Full palette label of a surviving inserted host vertex

The literal dependent insertion carries every surviving host label
unchanged. This strengthens shore-tag preservation to the complete
`Bool × ℕ` palette label, which is needed to compare the declared
slot sort at an old port in official recovered rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- The label of a surviving host vertex after insertion is its label in the host. -/
theorem insertedSurvivingHostVertex_label
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (old : {vertex : Fin input.host.shape.vertexCount //
      vertex ≠ input.removed}) :
    (LabelledCode.insertOrientedDependent input).signatureCode
        (insertedSurvivingHostVertex input old) =
      input.host.signatureCode old.val := by
  simp [insertedSurvivingHostVertex,
    LabelledCode.insertOrientedDependent,
    LabelledCode.glueInterfaceDependent,
    LabelledCode.prepareOrientedInsertionDependent,
    LabelledCode.preparedOrientedUnionDependent,
    LabelledCode.disjointUnionDependent,
    LabelledCode.ValidOrientedInsertionInputDependent.hostExcision,
    LabelledCode.exciseDependent,
    Fin.addCases, Fin.cast, Fin.castAdd]
  congr 1
  apply congrArg Subtype.val
  apply (input.host.shape.survivingVertexEquiv input.removed).injective
  apply Fin.ext
  simp [Fin.castLT]

end SymPlGH.Bridge
