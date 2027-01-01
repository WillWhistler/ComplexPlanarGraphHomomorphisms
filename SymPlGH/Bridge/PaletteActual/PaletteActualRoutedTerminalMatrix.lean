module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalProgram

/-!
# Matrix law for the physical terminal permutation

The final same-width reciprocal-crossing sandwich applies the
remaining typed permutation to a diagonal operator. Its projective
scalar is the fixed reciprocal crossing scalar raised to the adjacent
word length.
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

/-- The sandwich machine has an exact matrix law with fixed
projective scalar for any typed terminal permutation. -/
theorem FixedActualCSPRoutingResources.routedLastPairSandwichProgram_matrix
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (table : (Fin (n + 1) → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette (n + 1))
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    let scalar : Fˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable n permutation).length
    ∃ routed : ActualPaletteFixedWidthOperator palette (n + 1),
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (initial.asAnyWidth,
          (⟨n,
            (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1)) = routed.asAnyWidth ∧
      routed.val.operatorMatrix =
        (scalar : F) • Matrix.diagonal
          (fun input => table (input ∘ permutation)) := by
  dsimp only
  let tableCode : FinitePermutationTable :=
    ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩
  let scalar : Fˣ := R.inverseCrossingScalar ^
    (adjacentWordOfTable n permutation).length
  obtain ⟨inverse, hinverseRun, hinverseMatrix⟩ :=
    actualPermutationTableInverseWriter_matrix palette
      signatureEncoding n R.inverseCrossing.val.itemCount
      permutation R.weight R.weight_nonzero
      R.inverseCrossingScalar R.inverseCrossing
      R.inverseCrossing_matrix (le_refl _)
  have hinverseAny :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (tableCode, n + 1)).2 = inverse.asAnyWidth :=
    congrArg Prod.snd hinverseRun
  obtain ⟨routed, hroutedRun, hroutedMatrix, _hfull⟩ :=
    actualPermutationTableDiagonalSandwichProgram_matrix palette
      signatureEncoding n R.crossing.val.itemCount
      permutation R.weight R.weight_nonzero R.crossing.val
      R.crossing.property
      (by simpa only [rectangularOperatorMatrix_square] using
        R.crossing_matrix)
      (le_refl _) table initial inverse hdiagonal scalar
      hinverseMatrix
  refine ⟨routed, ?_, hroutedMatrix⟩
  have hrouteRun :
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
          (((((tableCode, n + 1), R.crossing.asAnyWidth),
            R.crossing.val.itemCount), initial.asAnyWidth),
            ((actualPermutationTableInverseWriter palette
              signatureEncoding R.inverseCrossing
                R.inverseCrossing.val.itemCount).run
                  (tableCode, n + 1)).2) =
        routed.asAnyWidth := by
    rw [hinverseAny]
    exact hroutedRun
  have hrouteSandwich :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (initial.asAnyWidth, (tableCode, n + 1)) =
          routed.asAnyWidth := by
    simpa only [R.routedLastPairSandwichProgram_run] using
      hrouteRun
  simpa only [tableCode] using hrouteSandwich

/-- The terminal table client substitutes the actual current width
without unfolding the reciprocal-crossing sandwich. -/
theorem FixedActualCSPRoutingResources.routedTerminalTableProgram_run_of_width
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current : ActualPaletteAnyWidthOperator palette)
    (table : FinitePermutationTable)
    (width : ℕ)
    (final : ActualPaletteAnyWidthOperator palette)
    (hwidth : current.val.1 = width)
    (hrun :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (current, (table, width)) = final) :
    (R.routedTerminalTableProgram signatureEncoding).run
      (current, table) = final := by
  have hstep := R.routedTerminalTableProgram_run
    signatureEncoding current table
  rw [hwidth] at hstep
  exact hstep.trans hrun

/-- The costed terminal table client applies its typed permutation to
the current diagonal at unchanged width. -/
theorem FixedActualCSPRoutingResources.routedTerminalTableProgram_matrix
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (table : (Fin (n + 1) → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette (n + 1))
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    let scalar : Fˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable n permutation).length
    ∃ routed : ActualPaletteFixedWidthOperator palette (n + 1),
      (R.routedTerminalTableProgram signatureEncoding).run
        (initial.asAnyWidth,
          ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩) =
        routed.asAnyWidth ∧
      routed.val.operatorMatrix =
        (scalar : F) • Matrix.diagonal
          (fun input => table (input ∘ permutation)) := by
  dsimp only
  let tableCode : FinitePermutationTable :=
    ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩
  obtain ⟨routed, hrun, hmatrix⟩ :=
    R.routedLastPairSandwichProgram_matrix signatureEncoding
      n permutation table initial hdiagonal
  refine ⟨routed, ?_, hmatrix⟩
  have hwidth : initial.asAnyWidth.val.1 = n + 1 := rfl
  have hrunCode :
      (R.routedLastPairSandwichProgram signatureEncoding).run
        (initial.asAnyWidth, (tableCode, n + 1)) =
          routed.asAnyWidth := by
    simpa only [tableCode] using hrun
  have hterminal :
      (R.routedTerminalTableProgram signatureEncoding).run
        (initial.asAnyWidth, tableCode) = routed.asAnyWidth :=
    R.routedTerminalTableProgram_run_of_width
      signatureEncoding initial.asAnyWidth tableCode
        (n + 1) routed.asAnyWidth hwidth hrunCode
  simpa only [tableCode] using hterminal

end SymPlGH.Bridge
