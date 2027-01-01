module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrintedFamily
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderCircles
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionUnitScalar
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionZeroCircles

/-!
# Exact resources for the printed Boolean copy family

Each dynamically printed replacement has projective scalar one and
no free circles. These facts apply to every valid temporary label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

/-- The printed copy family has unit scalar. -/
theorem BooleanCSPFixedRightResource.copyFamilyPrinted_unitScalar :
    (right.copyFamilyPrinted P problem numbering).UnitScalar P
      (booleanDirectCopySignatures problem numbering) [] := by
  intro arity label hvalid hforeign
  exact right.copyFamilyPrinted_scalar P problem numbering
    arity label hvalid hforeign

private theorem printedGadgetCircles_transport
    (newLeft newRight : List (Statement.Signature P.K 2))
    {arity₁ arity₂ : ℕ} {label₁ label₂ : Bool × ℕ}
    (hArity : arity₁ = arity₂) (hLabel : label₁ = label₂)
    (h : AdjoinedGadgetRealization P newLeft newRight arity₁ label₁ =
      AdjoinedGadgetRealization P newLeft newRight arity₂ label₂)
    (actual : AdjoinedGadgetRealization P newLeft newRight arity₁ label₁) :
    ((h ▸ actual) :
      AdjoinedGadgetRealization P newLeft newRight arity₂ label₂).gadget.shape.circles =
      actual.gadget.shape.circles := by
  cases hArity
  cases hLabel
  cases h
  rfl

/-- The printed copy family has no closed circles. -/
theorem BooleanCSPFixedRightResource.copyFamilyPrinted_zeroCircles :
    (right.copyFamilyPrinted P problem numbering).ZeroCircles P
      (booleanDirectCopySignatures problem numbering) [] := by
  intro arity label hvalid hforeign
  let witness := booleanTemporaryForeignLabel_variable
    problem numbering P.palette arity label hvalid hforeign
  let v := Classical.choose witness
  have hlabel : label =
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val) :=
    (Classical.choose_spec witness).1
  have harity : arity = booleanLeftArity problem v :=
    (Classical.choose_spec witness).2
  simp only [BooleanCSPFixedRightResource.copyFamilyPrinted]
  rw [printedGadgetCircles_transport P
    (booleanDirectCopySignatures problem numbering) []
    harity.symm hlabel.symm]
  rw [booleanPrintedFixedCopyRealization_gadget]
  change (printedCopyPaletteCode P.palette right.copy
    (booleanCopyDegree problem v)).shape.circles = 0
  exact printedCopySpider_circles P.palette right.copy
    (booleanCopyDegree problem v)

end SymPlGH.Bridge
