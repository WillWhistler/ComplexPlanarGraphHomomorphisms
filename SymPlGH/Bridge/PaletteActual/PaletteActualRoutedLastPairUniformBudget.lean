module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairItemCount

/-!
# Uniform structural budget for decreasing-width routed steps

The source width bounds every later width. Replacing each quadratic
route-word count by the source-width polynomial gives one fixed unary
budget per physical step, independent of the actual permutation.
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

/-- Source-width polynomial bounding every later routed step. -/
def FixedActualCSPRoutingResources.routedUniformItemBudget
    (R : FixedActualCSPRoutingResources palette L)
    (sourceWidth : ℕ) : ℕ :=
  let word := sourceWidth * (2 * sourceWidth + 1)
  (4 * sourceWidth + word *
    (4 * sourceWidth + R.crossing.val.itemCount)) +
  (4 * sourceWidth + word *
    (4 * sourceWidth + R.inverseCrossing.val.itemCount)) +
  8 * sourceWidth + R.crossing.val.itemCount +
    R.inverseCurl.val.itemCount

/-- Every decreasing step fits the one budget computed from the
original source width. -/
theorem FixedActualCSPRoutingResources.routedStepItemBudget_le_uniform
    (R : FixedActualCSPRoutingResources palette L)
    (left sourceWidth : ℕ)
    (hwidth : left + 2 ≤ sourceWidth) :
    R.routedStepItemBudget left ≤
      R.routedUniformItemBudget sourceWidth := by
  dsimp [routedStepItemBudget, routedUniformItemBudget]
  gcongr <;> omega

private theorem fixedWidth_eq_of_asAnyWidth_eq {width : ℕ}
    (first second : ActualPaletteFixedWidthOperator palette width)
    (h : first.asAnyWidth = second.asAnyWidth) :
    first = second := by
  apply Subtype.ext
  exact eq_of_heq (Sigma.mk.inj_iff.mp
    (congrArg Subtype.val h)).2

/-- The one-step matrix and count theorems describe the same physical
output code, so both properties can be retained together. -/
theorem FixedActualCSPRoutingResources.routedLastPairTableStepProgram_diagonal_itemCount_le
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
      final.val.operatorMatrix =
        Matrix.diagonal
          (R.routedIdentifyStepTable left permutation table) ∧
      final.val.itemCount ≤
        initial.val.itemCount + R.routedStepItemBudget left := by
  obtain ⟨countCode, hcountRun, hcount⟩ :=
    R.routedLastPairTableStepProgram_itemCount_le
      signatureEncoding left permutation table initial hdiagonal
  obtain ⟨diagonalCode, hdiagonalRun, hdiagonalMatrix⟩ :=
    R.routedLastPairTableStepProgram_diagonal
      signatureEncoding left permutation table initial hdiagonal
  have heq : countCode = diagonalCode :=
    fixedWidth_eq_of_asAnyWidth_eq countCode diagonalCode
      (hcountRun.symm.trans hdiagonalRun)
  subst countCode
  exact ⟨diagonalCode, hdiagonalRun, hdiagonalMatrix, hcount⟩

end SymPlGH.Bridge
