module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalSchedule
public import SymPlGH.Bridge.PaletteActual.PaletteActualPlacedFactorItemCount

/-!
# Structural growth of one physical routed identification

A route and reciprocal route each have a quadratic-word item bound.
The diagonal sandwich adds their item counts to the current actual
operator. The last-pair curl then adds a linear width term and the two
fixed local gadget counts. This is the needed one-step estimate for a
polynomial cap across a decreasing-width schedule.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Sum of the two quadratic route-code bounds and the linear
last-pair closing bound at the displayed source width. -/
def FixedActualCSPRoutingResources.routedStepItemBudget
    (R : FixedActualCSPRoutingResources palette L)
    (left : ℕ) : ℕ :=
  let width := left + 2
  let word := width * (2 * (left + 1) + 1)
  (4 * width + word * (4 * width + R.crossing.val.itemCount)) +
    (4 * width + word *
      (4 * width + R.inverseCrossing.val.itemCount)) +
    8 * width + R.crossing.val.itemCount +
      R.inverseCurl.val.itemCount

/-- One typed diagonal is routed, identified, and returned as a
complete actual code with additive structural growth. -/
theorem FixedActualCSPRoutingResources.routedLastPairTableStepProgram_itemCount_le
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : (Fin (left + 2) → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette (left + 2))
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    ∃ final : ActualPaletteFixedWidthOperator palette (left + 1),
      (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.asAnyWidth,
          ⟨left + 1,
            (permutation : Fin (left + 2) → Fin (left + 2))⟩) =
        final.asAnyWidth ∧
      final.val.itemCount ≤
        initial.val.itemCount + R.routedStepItemBudget left := by
  let width := left + 2
  let tableCode : FinitePermutationTable :=
    ⟨left + 1,
      (permutation : Fin (left + 2) → Fin (left + 2))⟩
  let routeSource : ((FinitePermutationTable × ℕ) ×
      ActualPaletteAnyWidthOperator palette) × ℕ :=
    (((tableCode, width), R.crossing.asAnyWidth),
      R.crossing.val.itemCount)
  obtain ⟨route, hrouteRun, hrouteCount⟩ :=
    actualPermutationTableDirectProgram_itemCount palette
      signatureEncoding (left + 1) R.crossing.val.itemCount
      permutation R.crossing.val R.crossing.property (le_refl _)
  have hrouteAny :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run routeSource).2 =
          route.asAnyWidth := by
    exact congrArg Prod.snd hrouteRun
  obtain ⟨inverse, hinverseRun, hinverseMatrix⟩ :=
    actualPermutationTableInverseWriter_matrix palette
      signatureEncoding (left + 1)
      R.inverseCrossing.val.itemCount permutation R.weight
      R.weight_nonzero R.inverseCrossingScalar R.inverseCrossing
      R.inverseCrossing_matrix (le_refl _)
  obtain ⟨inverseCountCode, hinverseCountRun,
      hinverseCountBound⟩ :=
    actualPermutationTableInverseWriter_itemCount palette
      signatureEncoding (left + 1)
      R.inverseCrossing.val.itemCount permutation
      R.inverseCrossing.val R.inverseCrossing.property (le_refl _)
  have hinverseAny :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (tableCode, width)).2 = inverse.asAnyWidth := by
    exact congrArg Prod.snd hinverseRun
  have hinverseCodeEq :
      inverseCountCode.asAnyWidth = inverse.asAnyWidth := by
    exact (congrArg Prod.snd hinverseCountRun).symm.trans
      hinverseAny
  have hrouteBound : route.val.itemCount ≤
      4 * width +
        (width * (2 * (left + 1) + 1)) *
          (4 * width + R.crossing.val.itemCount) := by
    simpa only [width, show left + 1 + 1 = left + 2 by omega]
      using hrouteCount
  have hinverseCountBound' : inverseCountCode.val.itemCount ≤
      4 * width +
        (width * (2 * (left + 1) + 1)) *
          (4 * width + R.inverseCrossing.val.itemCount) := by
    simpa only [width, show left + 1 + 1 = left + 2 by omega]
      using hinverseCountBound
  have hinverseCount : inverse.val.itemCount ≤
      4 * width +
        (width * (2 * (left + 1) + 1)) *
          (4 * width + R.inverseCrossing.val.itemCount) := by
    have hsame := congrArg
      (fun code : ActualPaletteAnyWidthOperator palette =>
        code.val.2.itemCount) hinverseCodeEq
    change inverseCountCode.val.itemCount =
      inverse.val.itemCount at hsame
    omega
  let routeScalar : Fˣ := R.inverseCrossingScalar ^
    (adjacentWordOfTable (left + 1) permutation).length
  obtain ⟨routed, hroutedRun, _hroutedMatrix, _hfull⟩ :=
    actualPermutationTableDiagonalSandwichProgram_matrix palette
      signatureEncoding (left + 1) R.crossing.val.itemCount
      permutation R.weight R.weight_nonzero R.crossing.val
      R.crossing.property
      (by simpa only [rectangularOperatorMatrix_square] using
        R.crossing_matrix)
      (le_refl _) table initial inverse hdiagonal routeScalar
      hinverseMatrix
  have hsandwichCount :=
    actualPermutationTableDiagonalSandwichProgram_itemCount_le
      palette signatureEncoding width routeSource route initial
        inverse hrouteAny
  have hroutedRunCode :
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
          ((routeSource, initial.asAnyWidth), inverse.asAnyWidth) =
            routed.asAnyWidth := by
    simpa [routeSource, width, tableCode,
      actualTwoWireCrossingAsAnyWidth,
      ActualPaletteFixedWidthOperator.asAnyWidth] using hroutedRun
  have hroutedCount : routed.val.itemCount ≤
      route.val.itemCount + initial.val.itemCount +
        inverse.val.itemCount := by
    rw [hroutedRunCode] at hsandwichCount
    exact hsandwichCount
  obtain ⟨final, hlastRun, hlastCount⟩ :=
    actualPaletteLastPairStepProgram_itemCount_le palette
      signatureEncoding R.crossing R.inverseCurl left routed
  refine ⟨final, ?_, ?_⟩
  · have hrouteRun :
        (actualPermutationTableDiagonalSandwichProgram palette
          signatureEncoding).run
            ((routeSource, initial.asAnyWidth),
              ((actualPermutationTableInverseWriter palette
                signatureEncoding R.inverseCrossing
                  R.inverseCrossing.val.itemCount).run
                    (tableCode, width)).2) =
          routed.asAnyWidth := by
      rw [hinverseAny]
      exact hroutedRunCode
    have hrouteSandwich :
        (R.routedLastPairSandwichProgram signatureEncoding).run
          (initial.asAnyWidth, (tableCode, width)) =
            routed.asAnyWidth := by
      simpa only [R.routedLastPairSandwichProgram_run,
        routeSource] using hrouteRun
    have hstep :
        (R.routedLastPairStepProgram signatureEncoding).run
          (initial.asAnyWidth, (tableCode, width)) =
            final.asAnyWidth :=
      R.routedLastPairStepProgram_run_of_sandwich
        signatureEncoding initial.asAnyWidth tableCode width
          routed.asAnyWidth final.asAnyWidth
          hrouteSandwich hlastRun
    have hwidth : initial.asAnyWidth.val.1 = width := rfl
    have htableStep :
        (R.routedLastPairTableStepProgram signatureEncoding).run
          (initial.asAnyWidth, tableCode) = final.asAnyWidth :=
      R.routedLastPairTableStepProgram_run_of_width
        signatureEncoding initial.asAnyWidth tableCode width
          final.asAnyWidth hwidth hstep
    simpa only [tableCode] using htableStep
  · change final.val.itemCount ≤ initial.val.itemCount +
      ((4 * width +
        (width * (2 * (left + 1) + 1)) *
          (4 * width + R.crossing.val.itemCount)) +
        (4 * width +
          (width * (2 * (left + 1) + 1)) *
            (4 * width + R.inverseCrossing.val.itemCount)) +
        8 * width + R.crossing.val.itemCount +
          R.inverseCurl.val.itemCount)
    omega

end SymPlGH.Bridge
