module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyDynamicFold
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderSize
public import SymPlGH.Encoding.ListSizeMonotone
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionResources

/-!
# Source-paid structural bounds for printed Boolean copy gadgets

The complete public incidence word physically stores every occurrence
port. A variable's degree is bounded by that word length, including
repeated occurrences and empty rows. The fixed three-label spider
construction then gives one uniform structural bound for every
input-dependent temporary copy label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

/-- The structural cost of a labelled gadget is bounded by twice its
complete shape item count. -/
theorem gadgetStructuralCost_le_two_itemCount
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    gadgetStructuralCost code ≤ 2 * code.shape.itemCount := by
  simp only [gadgetStructuralCost, ShapeCode.itemCount]
  omega

/-- One coefficient, fixed by the three palette resources, pays for
every temporary replacement gadget at every input variable. -/
def printedCopyStructuralSourceCoefficient
    (resource : BooleanFiniteCopyResource P.palette) : ℕ :=
  2 * (printedCopySeedItemCount P.palette resource +
    (resource.forkBoundary P.palette).gadget.itemCount + 1)

end SymPlGH.Bridge
