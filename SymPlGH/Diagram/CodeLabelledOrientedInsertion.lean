module

public import SymPlGH.Diagram.CodeLabelledGlueFoldMachine
public import SymPlGH.Diagram.CodeLabelledBoundaryReverseMachine
public import SymPlGH.Diagram.CodeOrientedSubstitution
public import SymPlGH.Source.ShapeOrientedInterfaceSubadditivity

/-!
# Oriented vertex insertion for fixed-type labelled codes

This module assembles the exact labelled operations already carrying finite
TM2 programs: vertex excision, gadget boundary reversal, disjoint union, and
complete interface gluing. The resulting dependent code has the same shape
as the orientation-explicit substitution used by planar gadgets. The finite
bit-time composition and input/output encoding transport are in
`CodeLabelledOrientedInsertionMachine`.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- A valid host vertex and a valid gadget with the matching ordered
interface size. -/
structure ValidOrientedInsertionInput (α : Type) where
  host : LabelledCode (fun _ => α)
  gadget : LabelledCode (fun _ => α)
  hostWellFormed : host.shape.WellFormed
  gadgetWellFormed : gadget.shape.WellFormed
  removed : Fin host.shape.vertexCount
  interfaceEq : gadget.shape.boundaryCount = host.shape.arity removed

/-- The selected host vertex as a valid labelled-excision input. -/
def ValidOrientedInsertionInput.hostExcision {α : Type}
    (input : ValidOrientedInsertionInput α) :
    ValidVertexExcisionInput α where
  code := input.host
  wellFormed := input.hostWellFormed
  removed := input.removed

/-- The labelled disjoint union after exposing the host ports and reversing
the gadget boundary. -/
noncomputable def preparedOrientedUnion {α : Type}
    (input : ValidOrientedInsertionInput α) :
    LabelledCode (fun _ => α) :=
  disjointUnionConstant
    (exciseConstant input.hostExcision)
    (reverseBoundaryConstant input.gadget)

/-- The prepared flat boundary has the host outer block followed by both
interface blocks; the full input for the valid interface-fold machine. -/
noncomputable def prepareOrientedInsertion {α : Type}
    (input : ValidOrientedInsertionInput α) :
    ValidInterfaceGlueInput α where
  shapeInput :=
    { outer := input.host.shape.boundaryCount
      arity := input.host.shape.arity input.removed
      input :=
        ShapeCode.prepareSubstitution
          input.host.shape input.hostWellFormed input.removed
          input.gadget.shape.reverseBoundary
          (input.gadget.shape.reverseBoundary_wellFormed
            input.gadgetWellFormed)
          input.interfaceEq }
  signatureCode := (preparedOrientedUnion input).signatureCode

/-- Close the entire prepared interface, retaining every surviving host and
gadget label in their canonical vertex segments. -/
noncomputable def insertOrientedConstant {α : Type}
    (input : ValidOrientedInsertionInput α) :
    LabelledCode (fun _ => α) :=
  glueInterfaceConstant (prepareOrientedInsertion input)

/-- The assembled labelled insertion uses exactly the
orientation-explicit shape substitution. -/
theorem insertOrientedConstant_shape {α : Type}
    (input : ValidOrientedInsertionInput α) :
    (insertOrientedConstant input).shape =
      input.host.shape.substituteReversedBoundary
        input.hostWellFormed input.removed
        input.gadget.shape input.gadgetWellFormed
        input.interfaceEq := by
  rfl

/-- The inserted code retains exactly the host's external boundary and
keeps every gadget vertex after deleting the selected host vertex. -/
@[simp]
theorem insertOrientedConstant_boundaryCount {α : Type}
    (input : ValidOrientedInsertionInput α) :
    (insertOrientedConstant input).shape.boundaryCount =
      input.host.shape.boundaryCount := by
  rw [insertOrientedConstant_shape]
  exact ShapeCode.substituteReversedBoundary_boundaryCount
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape input.gadgetWellFormed input.interfaceEq

/-- Oriented insertion replaces one vertex by the gadget vertices. -/
@[simp]
theorem insertOrientedConstant_vertexCount {α : Type}
    (input : ValidOrientedInsertionInput α) :
    (insertOrientedConstant input).shape.vertexCount =
      (input.host.shape.vertexCount - 1) +
        input.gadget.shape.vertexCount := by
  rw [insertOrientedConstant_shape]
  exact ShapeCode.substituteReversedBoundary_vertexCount
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape input.gadgetWellFormed input.interfaceEq

/-- Insertion deletes exactly the selected host label and appends all
gadget labels without altering their encoded values or order. -/
theorem flat_insertOrientedConstant {α : Type}
    (input : ValidOrientedInsertionInput α) :
    flat α (insertOrientedConstant input) =
      (input.host.shape.substituteReversedBoundary
          input.hostWellFormed input.removed
          input.gadget.shape input.gadgetWellFormed
          input.interfaceEq,
        (List.ofFn input.host.signatureCode).eraseIdx
            input.removed.val ++
          List.ofFn input.gadget.signatureCode) := by
  rw [insertOrientedConstant,
    flat_glueInterfaceConstant]
  rw [show
      (prepareOrientedInsertion input).shapeInput.input.glueInterface =
        input.host.shape.substituteReversedBoundary
          input.hostWellFormed input.removed
          input.gadget.shape input.gadgetWellFormed
          input.interfaceEq from rfl]
  change
    (input.host.shape.substituteReversedBoundary
        input.hostWellFormed input.removed
        input.gadget.shape input.gadgetWellFormed input.interfaceEq,
      List.ofFn (preparedOrientedUnion input).signatureCode) = _
  rw [show
      List.ofFn (preparedOrientedUnion input).signatureCode =
        (List.ofFn input.host.signatureCode).eraseIdx
            input.removed.val ++
          List.ofFn input.gadget.signatureCode by
    have hcut :
        List.ofFn (exciseConstant input.hostExcision).signatureCode =
          (List.ofFn input.host.signatureCode).eraseIdx
            input.removed.val := by
      simpa [flat, ValidOrientedInsertionInput.hostExcision] using
        congrArg Prod.snd (flat_exciseConstant input.hostExcision)
    change
      List.ofFn
          (Fin.append
            (exciseConstant input.hostExcision).signatureCode
            (reverseBoundaryConstant input.gadget).signatureCode) = _
    rw [List.ofFn_fin_append]
    change
      List.ofFn (exciseConstant input.hostExcision).signatureCode ++
        List.ofFn input.gadget.signatureCode = _
    rw [hcut]]

end SymPlGH.Diagram.LabelledCode
