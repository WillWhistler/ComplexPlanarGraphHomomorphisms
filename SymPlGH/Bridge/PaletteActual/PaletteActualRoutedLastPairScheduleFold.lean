module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairTableMatrix

/-!
# Dependent-width semantics of the physical routed fold

A typed identification schedule supplies one genuine permutation at
each decreasing width. The actual table-step program follows these
permutations, preserving a diagonal operator after each physical
identification. Its scalar includes both the reciprocal crossing word
and the inverse curl at every step. The terminal relabeling is not
performed by this fold.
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

/-- Exact diagonal table after one routed physical identification. -/
def FixedActualCSPRoutingResources.routedIdentifyStepTable
    (R : FixedActualCSPRoutingResources palette L)
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : (Fin (left + 2) → Domain d) → F) :
    (Fin (left + 1) → Domain d) → F :=
  fun assignment =>
    (R.inverseCurlScalar : F) *
      diagonalIdentifyLastTable left
        (fun input =>
          ((R.inverseCrossingScalar ^
            (adjacentWordOfTable (left + 1) permutation).length : Fˣ)
              : F) * table (input ∘ permutation)) assignment

/-- The physical matrix theorem has an ordinary diagonal, with the
entire projective scalar recorded pointwise in the table. -/
theorem FixedActualCSPRoutingResources.routedLastPairTableStepProgram_diagonal
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : (Fin (left + 2) → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette (left + 2))
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    ∃ next : ActualPaletteFixedWidthOperator palette (left + 1),
      (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.asAnyWidth,
          ⟨left + 1,
            (permutation : Fin (left + 2) → Fin (left + 2))⟩) =
        next.asAnyWidth ∧
      next.val.operatorMatrix =
        Matrix.diagonal (R.routedIdentifyStepTable left
          permutation table) := by
  obtain ⟨next, hrun, hmatrix⟩ :=
    R.routedLastPairTableStepProgram_matrix signatureEncoding
      left permutation table initial hdiagonal
  refine ⟨next, hrun, ?_⟩
  rw [hmatrix]
  classical
  ext row column
  simp only [Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul, routedIdentifyStepTable]
  split_ifs <;> simp

/-- Table produced by all decreasing-width physical steps; a final
bijection, if present, remains for the separate terminal route. -/
def DiagonalIdentificationSchedule.physicalStepTable
    (R : FixedActualCSPRoutingResources palette L)
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F) :
    (Fin target → Domain d) → F :=
  match schedule with
  | .done _ => table
  | .relabel _ _ => table
  | .step permutation tail =>
      tail.physicalStepTable R
        (R.routedIdentifyStepTable _ permutation table)

/-- The exact fold over a typed schedule ends at the dependent target
width and remains diagonal with the stepwise projective factors. -/
theorem FixedActualCSPRoutingResources.routedLastPairScheduleFold_diagonal
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table) :
    ∃ final : ActualPaletteFixedWidthOperator palette target,
      foldWords
        (R.routedLastPairTableStepProgram signatureEncoding).run
        (initial.asAnyWidth, schedule.stepRouteTables) =
          final.asAnyWidth ∧
      final.val.operatorMatrix =
        Matrix.diagonal (schedule.physicalStepTable R table) := by
  induction schedule with
  | done width =>
      exact ⟨initial, rfl, hdiagonal⟩
  | relabel n permutation =>
      exact ⟨initial, rfl, hdiagonal⟩
  | step permutation tail ih =>
      rename_i left target
      obtain ⟨next, hstep, hnextDiagonal⟩ :=
        R.routedLastPairTableStepProgram_diagonal
          signatureEncoding left permutation table initial hdiagonal
      obtain ⟨final, htail, hfinalDiagonal⟩ :=
        ih (R.routedIdentifyStepTable left permutation table)
          next hnextDiagonal
      refine ⟨final, ?_, hfinalDiagonal⟩
      simpa only [DiagonalIdentificationSchedule.stepRouteTables,
        foldWords, List.foldl_cons, hstep] using htail

/-- The costed capped fold has the same dependent-width diagonal
semantics whenever its supplied cap covers every true prefix. -/
theorem FixedActualCSPRoutingResources.routedLastPairCappedScheduleFold_diagonal
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (cap : ℕ)
    (hprefix : ∀ consumed remaining,
      schedule.stepRouteTables = consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
          (stateAfter
            (R.routedLastPairTableStepProgram signatureEncoding).run
            initial.asAnyWidth consumed) ≤ cap) :
    ∃ final : ActualPaletteFixedWidthOperator palette target,
      (R.routedLastPairCappedFoldProgram signatureEncoding).run
        ((cap, initial.asAnyWidth), schedule.stepRouteTables) =
          (cap, final.asAnyWidth) ∧
      final.val.operatorMatrix =
        Matrix.diagonal (schedule.physicalStepTable R table) := by
  obtain ⟨final, hfold, hmatrix⟩ :=
    R.routedLastPairScheduleFold_diagonal signatureEncoding
      schedule table initial hdiagonal
  refine ⟨final, ?_, hmatrix⟩
  rw [R.routedLastPairCappedFoldProgram_run_of_prefixBound
    signatureEncoding cap initial.asAnyWidth
      schedule.stepRouteTables hprefix]
  rw [hfold]

end SymPlGH.Bridge
