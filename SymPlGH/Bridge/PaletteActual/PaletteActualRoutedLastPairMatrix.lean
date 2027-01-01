module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairStep

/-!
# Exact matrix law for the physical routed identification step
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

/-- A certified route table, fixed reciprocal route and fixed curl
produce the exact repeated-coordinate diagonal at the next width.
The two projective scalars remain visible in the table. -/
theorem FixedActualCSPRoutingResources.routedLastPairStepProgram_matrix
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : (Fin (left + 2) → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette (left + 2))
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    let routeScalar : Fˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable (left + 1) permutation).length
    ∃ final : ActualPaletteFixedWidthOperator palette (left + 1),
      (R.routedLastPairStepProgram signatureEncoding).run
          (initial.asAnyWidth,
            (⟨left + 1,
              (permutation : Fin (left + 2) → Fin (left + 2))⟩,
              left + 2)) = final.asAnyWidth ∧
      final.val.operatorMatrix = (R.inverseCurlScalar : F) •
        Matrix.diagonal
          (diagonalIdentifyLastTable left
            (fun assignment =>
              (routeScalar : F) *
                table (assignment ∘ permutation))) := by
  dsimp only
  let tableCode : FinitePermutationTable :=
    ⟨left + 1,
      (permutation : Fin (left + 2) → Fin (left + 2))⟩
  let routeScalar : Fˣ := R.inverseCrossingScalar ^
    (adjacentWordOfTable (left + 1) permutation).length
  obtain ⟨inverse, hinverseRun, hinverseMatrix⟩ :=
    actualPermutationTableInverseWriter_matrix palette
      signatureEncoding (left + 1)
      R.inverseCrossing.val.itemCount permutation R.weight
      R.weight_nonzero R.inverseCrossingScalar R.inverseCrossing
      R.inverseCrossing_matrix (le_refl _)
  have hinverseAny :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (tableCode, left + 2)).2 = inverse.asAnyWidth := by
    exact congrArg Prod.snd hinverseRun
  obtain ⟨routed, hroutedRun, hroutedMatrix, _hfull⟩ :=
    actualPermutationTableDiagonalSandwichProgram_matrix palette
      signatureEncoding (left + 1) R.crossing.val.itemCount
      permutation R.weight R.weight_nonzero R.crossing.val
      R.crossing.property
      (by simpa only [rectangularOperatorMatrix_square] using
        R.crossing_matrix)
      (le_refl _) table initial inverse hdiagonal routeScalar
      hinverseMatrix
  let routedTable : (Fin (left + 2) → Domain d) → F :=
    fun assignment => (routeScalar : F) *
      table (assignment ∘ permutation)
  have hrouteDiagonal :
      routed.val.operatorMatrix = Matrix.diagonal routedTable := by
    rw [hroutedMatrix]
    classical
    ext row column
    simp only [Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, routedTable]
    split_ifs <;> simp
  let lastInput : ActualPaletteLastPairInput palette :=
    ⟨(left, routed.asAnyWidth), rfl⟩
  obtain ⟨final, hfinalRun, hfinalMatrix⟩ :=
    R.lastPairWriter_matrix signatureEncoding lastInput
      routedTable hrouteDiagonal
  refine ⟨final, ?_, hfinalMatrix⟩
  have hrouteRun :
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
          (((((tableCode, left + 2), R.crossing.asAnyWidth),
            R.crossing.val.itemCount), initial.asAnyWidth),
            ((actualPermutationTableInverseWriter palette
              signatureEncoding R.inverseCrossing
                R.inverseCrossing.val.itemCount).run
                  (tableCode, left + 2)).2) =
        routed.asAnyWidth := by
    rw [hinverseAny]
    exact hroutedRun
  have hrouteSandwich :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (initial.asAnyWidth, (tableCode, left + 2)) =
          routed.asAnyWidth := by
    simpa only [R.routedLastPairSandwichProgram_run] using
      hrouteRun
  have hlastRun :
      (actualPaletteLastPairStepProgram palette signatureEncoding
        R.crossing R.inverseCurl).run (routed.asAnyWidth, ()) =
          final.asAnyWidth :=
    (actualPaletteLastPairStepProgram_run_valid palette
      signatureEncoding R.crossing R.inverseCurl lastInput).trans
        hfinalRun
  have hstep :=
    R.routedLastPairStepProgram_run_of_sandwich
      signatureEncoding initial.asAnyWidth tableCode (left + 2)
      routed.asAnyWidth final.asAnyWidth hrouteSandwich hlastRun
  simpa only [tableCode] using hstep

end SymPlGH.Bridge
