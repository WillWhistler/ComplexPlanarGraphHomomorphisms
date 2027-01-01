module

public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentMachine
/-!
# Constant-type label rows under dependent insertion

The dependent insertion machinery also serves constant label types.
Its output list deletes one host label and appends the gadget row.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- With constant labels, the flat form of an oriented insertion is the substituted shape together
    with the host labels with the removed vertex erased, followed by the gadget labels. -/
theorem flat_insertOrientedDependent_constant
    {α : Type}
    (input : ValidOrientedInsertionInputDependent (fun _ => α)) :
    flat α (insertOrientedDependent input) =
      (input.host.shape.substituteReversedBoundary
          input.hostWellFormed input.removed
          input.gadget.shape input.gadgetWellFormed input.interfaceEq,
        (List.ofFn input.host.signatureCode).eraseIdx input.removed.val ++
          List.ofFn input.gadget.signatureCode) := by
  let uniform : ValidOrientedInsertionInput α :=
    { host := input.host
      gadget := input.gadget
      hostWellFormed := input.hostWellFormed
      gadgetWellFormed := input.gadgetWellFormed
      removed := input.removed
      interfaceEq := input.interfaceEq }
  exact flat_insertOrientedConstant uniform

end SymPlGH.Diagram.LabelledCode
