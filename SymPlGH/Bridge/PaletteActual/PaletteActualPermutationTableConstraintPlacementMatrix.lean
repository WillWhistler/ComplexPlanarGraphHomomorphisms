module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableConstraintPlacementProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDiagonalSandwichMatrix

/-!
# Exact value of a placed diagonal constraint

This is the source-paid single-constraint operation:
an actual narrow diagonal is padded by identity wires and moved to the
coordinates specified by a finite permutation table. The complete
actual projective inverse gadget is an explicit source resource. A
full equality-language instance translator needs a separate compiler for
the constraint list, repeated arguments, and bound-variable traces.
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

/-- Width equality retypes an actual gadget without changing its
physical code or erased palette certificate. -/
private def retypeActualFixedWidth
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette first) :
    ActualPaletteFixedWidthOperator palette second :=
  h ▸ gadget

private theorem retypeActualFixedWidth_asAnyWidth
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette first) :
    (retypeActualFixedWidth h gadget).asAnyWidth =
      gadget.asAnyWidth := by
  cases h
  rfl

private theorem retypeActualFixedWidth_matrix
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette first)
    (row column : Fin second → Domain d) :
    (retypeActualFixedWidth h gadget).val.operatorMatrix row column =
      gadget.val.operatorMatrix
        (row ∘ Fin.cast h) (column ∘ Fin.cast h) := by
  cases h
  rfl

/-- A standard TM2 places one supplied actual diagonal table on a
chosen ordered subset of the cable wires. The table is read on the
first `width` coordinates after the supplied permutation. The inverse
code and its projective matrix equation are source-paid; no search for
that code is hidden in the complexity assertion. -/
theorem actualPermutationTableConstraintPlacementProgram_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n width padding localBudget : ℕ)
    (hwidth : width + padding = n + 1)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (hlocal : crossing.itemCount ≤ localBudget)
    (table : (Fin width → Domain d) → F)
    (narrow : ActualPaletteFixedWidthOperator palette width)
    (hnarrow : narrow.val.operatorMatrix = Matrix.diagonal table)
    (inverse : ActualPaletteFixedWidthOperator palette (n + 1))
    (scalar : Fˣ)
    (hinverse : inverse.val.operatorMatrix *
        adjacentWordMatrix weight
          ((adjacentWordOfTable n permutation).map
            (adjacentSlotOfFin n)) =
          (scalar : F) •
            (1 : Matrix (Fin (n + 1) → Domain d)
              (Fin (n + 1) → Domain d) F)) :
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableConstraintPlacementProgram palette
        signatureEncoding).run
          (((((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1),
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              localBudget), (narrow.asAnyWidth, padding)),
              inverse.asAnyWidth) = result.asAnyWidth ∧
      result.val.operatorMatrix =
        (scalar : F) • Matrix.diagonal
          (fun input : Fin (n + 1) → Domain d =>
            table ((input ∘ permutation) ∘
              Fin.cast hwidth ∘ Fin.castAdd padding)) := by
  obtain ⟨padded, hpad, hpadMatrix⟩ :=
    actualDiagonalRightPaddingProgram_matrix
      palette signatureEncoding width padding table narrow hnarrow
  let paddedWide : ActualPaletteFixedWidthOperator palette (n + 1) :=
    retypeActualFixedWidth hwidth padded
  have hpadWide :
      paddedWide.val.operatorMatrix =
        Matrix.diagonal
          (fun input : Fin (n + 1) → Domain d =>
            table (input ∘ Fin.cast hwidth ∘
              Fin.castAdd padding)) := by
    classical
    ext row column
    rw [retypeActualFixedWidth_matrix, hpadMatrix]
    simp only [Matrix.diagonal_apply]
    have hiff :
        (row ∘ Fin.cast hwidth = column ∘ Fin.cast hwidth) ↔
          row = column := by
      constructor
      · intro heq
        funext i
        have hi := congrFun heq (Fin.cast hwidth.symm i)
        simpa using hi
      · intro heq
        rw [heq]
    simp only [hiff]
    by_cases heq : row = column <;>
      simp [heq, Function.comp_def]
  have hpadAny :
      (actualDiagonalRightPaddingProgram palette
        signatureEncoding).run (narrow.asAnyWidth, padding) =
        paddedWide.asAnyWidth := by
    rw [hpad]
    exact (retypeActualFixedWidth_asAnyWidth
      hwidth padded).symm
  obtain ⟨result, hresult, hmatrixResult, _hfull⟩ :=
    actualPermutationTableDiagonalSandwichProgram_matrix
      palette signatureEncoding n localBudget permutation weight
      hweight crossing hactual hmatrix hlocal
      (fun input : Fin (n + 1) → Domain d =>
        table (input ∘ Fin.cast hwidth ∘
          Fin.castAdd padding))
      paddedWide inverse hpadWide scalar hinverse
  refine ⟨result, ?_, ?_⟩
  · rw [actualPermutationTableConstraintPlacementProgram_run,
      hpadAny]
    exact hresult
  · exact hmatrixResult

end SymPlGH.Bridge
