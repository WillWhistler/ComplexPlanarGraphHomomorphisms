module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairCappedFold

/-!
# Matrix law for the unary-width-eliminated physical route step
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Replace the redundant routed-step width by the actual current
operator width without unfolding the physical program. -/
theorem FixedActualCSPRoutingResources.routedLastPairTableStepProgram_run_of_width
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable)
    (width : ℕ)
    (final : ActualPaletteAnyWidthOperator palette)
    (hwidth : current.val.1 = width)
    (hrun :
      (R.routedLastPairStepProgram signatureEncoding).run
        (current, (table, width)) = final) :
    (R.routedLastPairTableStepProgram signatureEncoding).run
      (current, table) = final := by
  have hstep := R.routedLastPairTableStepProgram_run
    signatureEncoding current table
  rw [hwidth] at hstep
  exact hstep.trans hrun

/-- The table-client form of one physical routed step has the same
exact diagonal law as the source-paid unary-width form. -/
theorem FixedActualCSPRoutingResources.routedLastPairTableStepProgram_matrix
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
      (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.asAnyWidth,
          ⟨left + 1,
            (permutation : Fin (left + 2) → Fin (left + 2))⟩) =
        final.asAnyWidth ∧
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
  obtain ⟨final, hrun, hmatrix⟩ :=
    R.routedLastPairStepProgram_matrix signatureEncoding
      left permutation table initial hdiagonal
  refine ⟨final, ?_, hmatrix⟩
  have hwidth : initial.asAnyWidth.val.1 = left + 2 := rfl
  have hrunCode :
      (R.routedLastPairStepProgram signatureEncoding).run
        (initial.asAnyWidth, (tableCode, left + 2)) =
          final.asAnyWidth := by
    simpa only [tableCode] using hrun
  have hstep :
      (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.asAnyWidth, tableCode) = final.asAnyWidth :=
    R.routedLastPairTableStepProgram_run_of_width
      signatureEncoding initial.asAnyWidth tableCode (left + 2)
        final.asAnyWidth hwidth hrunCode
  simpa only [tableCode] using hstep

end SymPlGH.Bridge
