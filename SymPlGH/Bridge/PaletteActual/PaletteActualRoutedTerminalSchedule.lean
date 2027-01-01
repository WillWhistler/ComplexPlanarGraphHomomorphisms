module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalMatrix

/-!
# Physical completion of a positive-width identification schedule

The shrinking fold ends at the target width with an explicit scalar
and a pending terminal bijection. The same-width physical permutation
sandwich applies that bijection. Its diagonal is the full abstract
identified table, multiplied by the product of every route and curl
scalar. Width zero needs no terminal permutation and is separate.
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
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- On a positive target width, the complete physical route is the
full abstract identification table times a known nonzero scalar. -/
theorem FixedActualCSPRoutingResources.routedScheduleTerminal_diagonal
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    let terminalScalar : Fˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable n
        schedule.terminalPermutation).length
    ∃ final : ActualPaletteFixedWidthOperator palette (n + 1),
      (R.routedTerminalTableProgram signatureEncoding).run
        (foldWords
          (R.routedLastPairTableStepProgram signatureEncoding).run
          (initial.asAnyWidth, schedule.stepRouteTables),
          ⟨n, (schedule.terminalPermutation :
            Fin (n + 1) → Fin (n + 1))⟩) =
        final.asAnyWidth ∧
      final.val.operatorMatrix = Matrix.diagonal
        (fun assignment =>
          (terminalScalar : F) *
            schedule.physicalStepScalar R *
              schedule.applyTable table assignment) := by
  dsimp only
  let terminalScalar : Fˣ := R.inverseCrossingScalar ^
    (adjacentWordOfTable n schedule.terminalPermutation).length
  let terminalCode : FinitePermutationTable :=
    ⟨n, (schedule.terminalPermutation :
      Fin (n + 1) → Fin (n + 1))⟩
  obtain ⟨folded, hfold, hfoldDiagonal⟩ :=
    R.routedLastPairScheduleFold_diagonal signatureEncoding
      schedule table initial hdiagonal
  obtain ⟨final, hterminal, hterminalMatrix⟩ :=
    R.routedTerminalTableProgram_matrix signatureEncoding
      n schedule.terminalPermutation
      (schedule.physicalStepTable R table) folded
      hfoldDiagonal
  refine ⟨final, ?_, ?_⟩
  · rw [hfold]
    exact hterminal
  · rw [hterminalMatrix]
    classical
    ext row column
    by_cases h : row = column
    · subst column
      simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        ite_true, smul_eq_mul]
      rw [schedule.physicalStepTable_terminal_comp R table row]
      ring
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        ite_eq_right h, smul_zero]

end SymPlGH.Bridge
