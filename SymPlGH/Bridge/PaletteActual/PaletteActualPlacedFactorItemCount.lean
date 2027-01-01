module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationRouteItemCount
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalPaddingProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDiagonalSandwichProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableConstraintPlacementMatrix

/-!
# Structural bounds for physical diagonal placement

Actual vertical composition and right identity padding have explicit
item-count laws. These provide a source-paid generator budget for the
whole CSP word once combined with the fixed seed and route bounds.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- One checked-width physical composition adds at most the item
counts of its two complete source gadgets. -/
theorem actualPaletteAnyWidthWordStepProgram_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ)
    (first second : ActualPaletteFixedWidthOperator palette width) :
    (((actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (first.asAnyWidth, second.asAnyWidth)).val.2).itemCount ≤
      first.val.itemCount + second.val.itemCount := by
  have hvalue := actualPaletteAnyWidthWordStepProgram_run_sameWidth
    palette signatureEncoding width first.val second.val
      first.property second.property
  have hvalue' :
      ((actualPaletteAnyWidthWordStepProgram palette
        signatureEncoding).run
          (first.asAnyWidth, second.asAnyWidth)).val =
        (⟨width, first.val.verticalCompose second.val⟩ :
          AnyWidthOperator F d) := by
    simpa only [ActualPaletteFixedWidthOperator.asAnyWidth] using hvalue
  have hcount := congrArg
    (fun operator : AnyWidthOperator F d => operator.2.itemCount)
      hvalue'
  rw [hcount]
  change (first.val.verticalCompose second.val).itemCount ≤
    first.val.itemCount + second.val.itemCount
  have h := OrderedGadget.itemCount_verticalCompose_add_three_mul_le
    first.val second.val
  omega

/-- Padding a physical seed with right identity strands adds exactly
four structural items per strand, including any fixed seed circles. -/
theorem actualDiagonalRightPaddingProgram_itemCount
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width padding : ℕ)
    (seed : ActualPaletteFixedWidthOperator palette width) :
    (((actualDiagonalRightPaddingProgram palette
      signatureEncoding).run
        (seed.asAnyWidth, padding)).val.2).itemCount =
      seed.val.itemCount + 4 * padding := by
  rw [actualDiagonalRightPaddingProgram_run_val]
  change (seed.val.horizontalJuxtapose
    (OrderedGadget.identity F d padding)).itemCount = _
  rw [OrderedGadget.itemCount_horizontalJuxtapose,
    OrderedGadget.identity_itemCount]

/-- The diagonal sandwich performs exactly two checked-width vertical
gluings. Its item count is bounded by those of the routed word, padded
diagonal, and inverse word, with no assumption on their circle fields. -/
theorem actualPermutationTableDiagonalSandwichProgram_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ)
    (routeSource : ((FinitePermutationTable × ℕ) ×
      ActualPaletteAnyWidthOperator palette) × ℕ)
    (route diagonal inverse :
      ActualPaletteFixedWidthOperator palette width)
    (hroute :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run routeSource).2 =
          route.asAnyWidth) :
    (((actualPermutationTableDiagonalSandwichProgram palette
      signatureEncoding).run
        ((routeSource, diagonal.asAnyWidth),
          inverse.asAnyWidth)).val.2).itemCount ≤
      route.val.itemCount + diagonal.val.itemCount +
        inverse.val.itemCount := by
  let step := actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding
  let middleAny := step.run
    (route.asAnyWidth, diagonal.asAnyWidth)
  have hmiddleValue : middleAny.val =
      (⟨width, route.val.verticalCompose diagonal.val⟩ :
        AnyWidthOperator F d) :=
    actualPaletteAnyWidthWordStepProgram_run_sameWidth
      palette signatureEncoding width route.val diagonal.val
        route.property diagonal.property
  have hmiddleActual : route.val.verticalCompose diagonal.val ∈
      (paletteRectangularGadgetClass palette).allowed width width := by
    have h := middleAny.property
    rw [hmiddleValue] at h
    exact h
  let middle : ActualPaletteFixedWidthOperator palette width :=
    ⟨route.val.verticalCompose diagonal.val, hmiddleActual⟩
  have hmiddle : middleAny = middle.asAnyWidth := by
    apply Subtype.ext
    exact hmiddleValue
  have hfirst := actualPaletteAnyWidthWordStepProgram_itemCount_le
    palette signatureEncoding width route diagonal
  have hsecond := actualPaletteAnyWidthWordStepProgram_itemCount_le
    palette signatureEncoding width middle inverse
  have hmiddleCount : middle.val.itemCount ≤
      route.val.itemCount + diagonal.val.itemCount := by
    change middle.asAnyWidth.val.2.itemCount ≤ _
    rw [← hmiddle]
    exact hfirst
  rw [actualPermutationTableDiagonalSandwichProgram_run, hroute]
  change (step.run (middleAny, inverse.asAnyWidth)).val.2.itemCount ≤ _
  rw [hmiddle]
  change ((actualPaletteAnyWidthWordStepProgram palette
    signatureEncoding).run
      (middle.asAnyWidth, inverse.asAnyWidth)).val.2.itemCount ≤ _
  omega

private def retypeCountGadget
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette first) :
    ActualPaletteFixedWidthOperator palette second :=
  h ▸ gadget

private theorem retypeCountGadget_asAnyWidth
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette first) :
    (retypeCountGadget h gadget).asAnyWidth =
      gadget.asAnyWidth := by
  cases h
  rfl

private theorem retypeCountGadget_itemCount
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette first) :
    (retypeCountGadget h gadget).val.itemCount =
      gadget.val.itemCount := by
  cases h
  rfl

/-- A physically printed placed constraint has no more items than
its routed word, narrow seed, identity padding, and inverse word.
The narrow diagonal resource is explicit; no matrix value is inferred
from the bytes. -/
theorem actualPermutationTableConstraintPlacementProgram_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n width padding localBudget : ℕ)
    (hwidth : width + padding = n + 1)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (route : ActualPaletteFixedWidthOperator palette (n + 1))
    (hroute :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1),
            actualTwoWireCrossingAsAnyWidth crossing hactual),
            localBudget)).2 = route.asAnyWidth)
    (table : (Fin width → Domain d) → F)
    (narrow : ActualPaletteFixedWidthOperator palette width)
    (hnarrow : narrow.val.operatorMatrix = Matrix.diagonal table)
    (inverse : ActualPaletteFixedWidthOperator palette (n + 1)) :
    (((actualPermutationTableConstraintPlacementProgram palette
      signatureEncoding).run
        (((((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1),
            actualTwoWireCrossingAsAnyWidth crossing hactual),
            localBudget), (narrow.asAnyWidth, padding)),
            inverse.asAnyWidth)).val.2).itemCount ≤
      route.val.itemCount + narrow.val.itemCount +
        4 * padding + inverse.val.itemCount := by
  obtain ⟨padded, hpadded, _⟩ :=
    actualDiagonalRightPaddingProgram_matrix palette
      signatureEncoding width padding table narrow hnarrow
  let paddedWide : ActualPaletteFixedWidthOperator palette (n + 1) :=
    retypeCountGadget hwidth padded
  have hpaddedWide :
      (actualDiagonalRightPaddingProgram palette
        signatureEncoding).run (narrow.asAnyWidth, padding) =
          paddedWide.asAnyWidth := by
    rw [hpadded]
    exact (retypeCountGadget_asAnyWidth hwidth padded).symm
  have hpadCount : paddedWide.val.itemCount =
      narrow.val.itemCount + 4 * padding := by
    rw [retypeCountGadget_itemCount]
    have h := actualDiagonalRightPaddingProgram_itemCount
      palette signatureEncoding width padding narrow
    rw [hpadded] at h
    exact h
  rw [actualPermutationTableConstraintPlacementProgram_run,
    hpaddedWide]
  have hbound :=
    actualPermutationTableDiagonalSandwichProgram_itemCount_le
      palette signatureEncoding (n + 1)
      (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
        n + 1), actualTwoWireCrossingAsAnyWidth crossing hactual),
        localBudget)
      route paddedWide inverse hroute
  omega

end SymPlGH.Bridge
