module

public import SymPlGH.Complexity.Structured.BooleanSquareReindex
public import SymPlGH.Complexity.Structured.BooleanFullPhaseDiagonalShrink
public import SymPlGH.Complexity.Structured.BooleanFullPhasePairShrink

/-!
# Exact finite-index interpretation of physical shrink packets

The complete pivot packets write row-major physical cells and phase
tags, then delete pivot rows and columns. On canonical `List.ofFn`
inputs, the resulting table is the canonical `List.ofFn` table of
the local pivot formulas, reindexed by the order-preserving survivor
equivalences. These are syntax identities, independent of any
abstract quadratic phase or bilinear form.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Encoding.IndexRemoval

private theorem rangeMap_eq_ofFn
    {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f =
      List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Both components of a selected physical diagonal shrink are
canonical finite-index tables on the one-index survivors. -/
theorem booleanFullDiagonalShrink_ofFn
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (pivot : Fin n)
    (hselected :
      (booleanFullDiagonalShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
        some (pivot.val, pivot.val)) :
    (booleanFullDiagonalShrink
      (booleanMatrixOfFn matrix,
        List.ofFn phases)).2 =
      (booleanMatrixOfFn
        (fun i j => booleanFullDiagonalCell
          ((pivot.val, booleanMatrixOfFn matrix),
            List.ofFn phases)
          (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
            pivot).symm i).val.val,
           ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
            pivot).symm j).val.val)),
       List.ofFn
        (fun i => booleanFullDiagonalUnary
          ((pivot.val, booleanMatrixOfFn matrix),
            List.ofFn phases)
          ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
            pivot).symm i).val.val)) := by
  let table : BooleanFullDiagonalStepInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  let context : BooleanFullDiagonalContext :=
    ((pivot.val, table.1), table.2)
  have hstep : (booleanFullDiagonalStep table).1 =
      some (pivot.val, pivot.val) := by
    simpa [table, booleanFullDiagonalShrink]
      using hselected
  have hpacket :=
    booleanFullDiagonalStep_selected_tables
      table (pivot.val, pivot.val) hstep
  have hmatrix :
      (List.replicate table.1.length
        table.1.length).splitLengths
          (booleanFullDiagonalStep table).2.2 =
        booleanMatrixOfFn
          (fun (i j : Fin n) =>
            booleanFullDiagonalCell context
              (i.val, j.val)) := by
    rw [hpacket.2]
    convert booleanSquareSplitAllPositions_ofFn
      table.1 (booleanFullDiagonalCell context) using 1;
        simp [table, booleanMatrixOfFn]
  have hphases :
      (booleanFullDiagonalStep table).2.1 =
        List.ofFn (fun i : Fin n =>
          booleanFullDiagonalUnary context i.val) := by
    rw [hpacket.1]
    convert rangeMap_eq_ofFn table.1.length
      (booleanFullDiagonalUnary context) using 1;
        simp [table, booleanMatrixOfFn]
  change (booleanFullDiagonalShrink table).2 = _
  apply Prod.ext
  · simp only [booleanFullDiagonalShrink]
    rw [hstep]
    simp only [Option.getD_some]
    rw [hmatrix]
    simpa [table, context] using
      booleanSquareEraseOne_ofFn
        (fun (i j : Fin n) =>
          booleanFullDiagonalCell context
            (i.val, j.val))
        pivot
  · simp only [booleanFullDiagonalShrink]
    rw [hstep]
    simp only [Option.getD_some]
    rw [hphases]
    simpa only [eraseOne] using
      (eraseOne_ofFn
        (fun i : Fin n =>
          booleanFullDiagonalUnary context i.val)
        pivot)

/-- Both components of a selected physical pair shrink are canonical
finite-index tables on the two-index survivors. -/
theorem booleanFullPhasePairShrink_ofFn
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (hselected :
      (booleanFullPhasePairShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
        some (first.val, second.val)) :
    (booleanFullPhasePairShrink
      (booleanMatrixOfFn matrix,
        List.ofFn phases)).2 =
      (booleanMatrixOfFn
        (fun i j => booleanFullPivotPair
          (((first.val, second.val),
            booleanMatrixOfFn matrix),
            List.ofFn phases)
          (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm i).val.val,
           ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm j).val.val)),
       List.ofFn
        (fun i => booleanFullPivotUnary
          (((first.val, second.val),
            booleanMatrixOfFn matrix),
            List.ofFn phases)
          ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm i).val.val)) := by
  let table : BooleanFullPhaseStepInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  let context : BooleanFullPhasePivotContext :=
    (((first.val, second.val), table.1), table.2)
  have hstep : (booleanFullPhaseStep table).1 =
      some (first.val, second.val) := by
    simpa [table, booleanFullPhasePairShrink]
      using hselected
  have hpacket :=
    booleanFullPhaseStep_selected_tables
      table (first.val, second.val) hstep
  have hmatrix :
      (List.replicate table.1.length
        table.1.length).splitLengths
          (booleanFullPhaseStep table).2.2.1 =
        booleanMatrixOfFn
          (fun (i j : Fin n) =>
            booleanFullPivotPair context
              (i.val, j.val)) := by
    rw [hpacket.2.1]
    convert booleanSquareSplitAllPositions_ofFn
      table.1 (booleanFullPivotPair context) using 1;
        simp [table, booleanMatrixOfFn]
  have hphases :
      (booleanFullPhaseStep table).2.1 =
        List.ofFn (fun i : Fin n =>
          booleanFullPivotUnary context i.val) := by
    rw [hpacket.1]
    convert rangeMap_eq_ofFn table.1.length
      (booleanFullPivotUnary context) using 1;
        simp [table, booleanMatrixOfFn]
  change (booleanFullPhasePairShrink table).2 = _
  apply Prod.ext
  · simp only [booleanFullPhasePairShrink]
    rw [hstep]
    simp only [Option.getD_some]
    rw [hmatrix]
    simpa [table, context] using
      booleanSquareEraseTwo_ofFn
        (fun (i j : Fin n) =>
          booleanFullPivotPair context
            (i.val, j.val))
        first second hdistinct
  · simp only [booleanFullPhasePairShrink]
    rw [hstep]
    simp only [Option.getD_some]
    rw [hphases]
    simpa only [eraseTwo] using
      (eraseTwo_ofFn
        (fun i : Fin n =>
          booleanFullPivotUnary context i.val)
        first second hdistinct)

end SymPlGH.Complexity.Structured
