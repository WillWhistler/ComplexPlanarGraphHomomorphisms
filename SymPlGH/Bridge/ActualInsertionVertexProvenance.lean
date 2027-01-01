module

public import SymPlGH.Bridge.Challenge.ChallengePaletteClosedRecoveryStart
public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentMachine

/-!
# Surviving host vertices in a literal dependent insertion

The actual constructor deletes one host vertex, retains every other
host vertex, and appends gadget vertices. This file identifies the
canonical injection of surviving host vertices into the output.
It is the first map needed to identify old edges through the official
false-side port numbering. Edge provenance additionally needs the
preserved colour and ordered-port claims.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- The vertex count of the actual dependent insertion, with the
surviving host block first. -/
theorem insertOrientedDependent_vertexCount
    {SignatureCode : ℕ → Type}
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      SignatureCode) :
    (LabelledCode.insertOrientedDependent input).shape.vertexCount =
      (input.host.shape.vertexCount - 1) +
        input.gadget.shape.vertexCount := by
  rw [LabelledCode.insertOrientedDependent_shape]
  exact ShapeCode.substituteReversedBoundary_vertexCount
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape input.gadgetWellFormed input.interfaceEq

/-- Numeric output vertex occupied by one surviving old host vertex. -/
noncomputable def insertedSurvivingHostVertex
    {SignatureCode : ℕ → Type}
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      SignatureCode)
    (old : {vertex : Fin input.host.shape.vertexCount //
      vertex ≠ input.removed}) :
    Fin (LabelledCode.insertOrientedDependent input).shape.vertexCount :=
  Fin.cast (insertOrientedDependent_vertexCount input).symm
    (Fin.castAdd input.gadget.shape.vertexCount
      (input.host.shape.survivingVertexEquiv input.removed old))

end SymPlGH.Bridge
