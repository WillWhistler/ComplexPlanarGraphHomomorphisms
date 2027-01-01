module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicScopeRouteTableProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableConstraintPlacementProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Costed public-scope placement of a supplied narrow actual diagonal

The public constraint and unary global width determine the canonical
route table and unary padding. One fixed actual weighted crossing is
a compiler parameter. The source still supplies a complete narrow
actual code and a complete inverse-route actual code. Their diagonal
and inverse equations are separate semantic hypotheses, not inferred
from the code bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- A placement input: a route input and an operator. -/
abbrev PublicConstraintPlacementWord
    (palette : Palette F d) :=
  PublicScopeRouteInput ×
    (ActualPaletteAnyWidthOperator palette ×
      ActualPaletteAnyWidthOperator palette)

/-- The bit encoding of `PublicConstraintPlacementWord palette`. -/
noncomputable def publicConstraintPlacementWordBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PublicConstraintPlacementWord palette) :=
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  prodBitEncoding publicScopeRouteInputBitEncoding
    (prodBitEncoding A A)

/-- The actual placement input is built from public incidence and
source-paid physical narrow/inverse codes. The public route table and
padding are calculated, not supplied. -/
noncomputable def publicConstraintPlacementWriter
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (localBudget : ℕ) :
    Program (PublicConstraintPlacementWord palette)
      (ActualPaletteAnyWidthOperator palette)
      (publicConstraintPlacementWordBitEncoding palette signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let U := unaryNatBitEncoding
  let R := publicScopeRouteInputBitEncoding
  let AA := prodBitEncoding A A
  let Input := prodBitEncoding R AA
  let route := projectFirst R AA
  let physical := projectSecond R AA
  let narrow := (projectFirst A A).comp physical
  let inverse := (projectSecond A A).comp physical
  let rawN := (projectSecond RawConstraint.bitEncoding U).restrictInput
    (predicate := fun pair : RawConstraint × ℕ =>
      ∀ value ∈ pair.1.scope, value < pair.2 + 1)
  let rawItem := (projectFirst RawConstraint.bitEncoding U).restrictInput
    (predicate := fun pair : RawConstraint × ℕ =>
      ∀ value ∈ pair.1.scope, value < pair.2 + 1)
  let count := rawN.comp route
  let width := successorUnary.comp count
  let item := rawItem.comp route
  let firstScope := RawConstraint.firstScopeProgram.comp item
  let firstCount := (lengthFramedList natBitEncoding).comp firstScope
  let padding := boundedUnarySubtract.comp (firstCount.fanout width)
  let table := publicScopeFinitePermutationTableProgram.comp route
  let swap := constant Input A
    (actualTwoWireCrossingAsAnyWidth crossing hactual)
  let budget := constant Input U localBudget
  let placementInput :=
    ((((table.fanout width).fanout swap).fanout budget).fanout
      (narrow.fanout padding)).fanout inverse
  exact (actualPermutationTableConstraintPlacementProgram palette
    signatureEncoding).comp placementInput

/-- Exact physical program input assembled from the public constraint;
only the narrow and inverse actual codes are copied from the source. -/
theorem publicConstraintPlacementWriter_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (localBudget : ℕ)
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1)
    (narrow inverse : ActualPaletteAnyWidthOperator palette) :
    (publicConstraintPlacementWriter palette signatureEncoding
      crossing hactual localBudget).run
        (⟨(item, n), hbound⟩, (narrow, inverse)) =
      (actualPermutationTableConstraintPlacementProgram palette
        signatureEncoding).run
          (((((⟨n, (publicScopeRoutePerm item (n + 1)
              hbound : Fin (n + 1) → Fin (n + 1))⟩, n + 1),
            actualTwoWireCrossingAsAnyWidth crossing hactual),
              localBudget),
            (narrow, n + 1 - item.firstScope.length)),
            inverse) := by
  rfl

end SymPlGH.Bridge
