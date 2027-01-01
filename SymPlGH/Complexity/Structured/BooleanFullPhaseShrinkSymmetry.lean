module

public import SymPlGH.Complexity.Structured.BooleanSquareReindex
public import SymPlGH.Complexity.Structured.BooleanFullPhaseLocalSymmetry
public import SymPlGH.Complexity.Structured.BooleanFullPhaseTerminalZero

/-!
# Symmetry through physical full-polar shrink packets

Local pivot cell formulas preserve symmetry. Row-major reconstruction
and canonical survivor reindexing carry that property through the
actual row/column deletion used by the costed shrink programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Encoding.IndexRemoval

/-- The list matrix built from a symmetric function `Fin n → Fin n → Bool` is symmetric. -/
theorem booleanMatrixOfFn_symmetricTotal
    {n : ℕ} (matrix : Fin n → Fin n → Bool)
    (hsymmetric : ∀ i j, matrix i j = matrix j i) :
    BooleanMatrixSymmetricTotal
      (booleanMatrixOfFn matrix) := by
  intro i j
  by_cases hi : i < n
  · by_cases hj : j < n
    · let fi : Fin n := ⟨i, hi⟩
      let fj : Fin n := ⟨j, hj⟩
      calc
        booleanMatrixGet (booleanMatrixOfFn matrix)
            (i, j) = matrix fi fj := by
          simpa [fi, fj] using
            booleanMatrixGet_ofFn matrix fi fj
        _ = matrix fj fi := hsymmetric fi fj
        _ = booleanMatrixGet
            (booleanMatrixOfFn matrix) (j, i) := by
          simpa [fi, fj] using
            (booleanMatrixGet_ofFn matrix fj fi).symm
    · simp [booleanMatrixGet,
        booleanMatrixOfFn, hi, hj]
  · by_cases hj : j < n
    · simp [booleanMatrixGet,
        booleanMatrixOfFn, hi, hj]
    · simp [booleanMatrixGet,
        booleanMatrixOfFn, hi, hj]

/-- The diagonal shrink of a table with symmetric polar matrix, at a selected pivot, again has
    symmetric polar matrix. -/
theorem booleanFullDiagonalShrink_symmetric
    (table : BooleanFullPhaseBranchInput)
    (hsymmetric : BooleanMatrixSymmetricTotal table.1)
    (pivot : BooleanMatrixPosition)
    (hselected :
      (booleanFullDiagonalShrink table).1 = some pivot) :
    BooleanMatrixSymmetricTotal
      (booleanFullDiagonalShrink table).2.1 := by
  obtain ⟨p, hp, rfl, _⟩ :=
    booleanFullDiagonalShrink_selected_sound
      table pivot hselected
  let pf : Fin table.1.length := ⟨p, hp⟩
  have hstep : (booleanFullDiagonalStep table).1 =
      some (p, p) := by
    simpa [booleanFullDiagonalShrink] using hselected
  let cell : Fin table.1.length →
      Fin table.1.length → Bool :=
    fun i j => booleanFullDiagonalCell
      ((p, table.1), table.2) (i.val, j.val)
  have hflat :=
    (booleanFullDiagonalStep_selected_tables
      table (p, p) hstep).2
  have hrows :
      (List.replicate table.1.length
        table.1.length).splitLengths
          (booleanFullDiagonalStep table).2.2 =
        booleanMatrixOfFn cell := by
    rw [hflat]
    exact booleanSquareSplitAllPositions_ofFn
      table.1 (booleanFullDiagonalCell
        ((p, table.1), table.2))
  have houtput :
      (booleanFullDiagonalShrink table).2.1 =
        booleanMatrixOfFn
          (fun i j => cell
            ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
              pf).symm i).val
            ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
              pf).symm j).val) := by
    simp only [booleanFullDiagonalShrink]
    rw [hstep]
    simp only [Option.getD_some]
    rw [hrows]
    exact booleanSquareEraseOne_ofFn cell pf
  rw [houtput]
  apply booleanMatrixOfFn_symmetricTotal
  intro i j
  exact booleanFullDiagonalCell_symmetric
    ((p, table.1), table.2) hsymmetric
    _ _

/-- The pair shrink of a table with symmetric polar matrix, at a selected pivot, again has
    symmetric polar matrix. -/
theorem booleanFullPhasePairShrink_symmetric
    (table : BooleanFullPhaseBranchInput)
    (hsymmetric : BooleanMatrixSymmetricTotal table.1)
    (pivot : BooleanMatrixPosition)
    (hselected :
      (booleanFullPhasePairShrink table).1 = some pivot) :
    BooleanMatrixSymmetricTotal
      (booleanFullPhasePairShrink table).2.1 := by
  obtain ⟨hp, hq, hpq, _⟩ :=
    booleanFullPhasePairShrink_selected_sound
      table pivot hselected
  rcases pivot with ⟨p, q⟩
  let pf : Fin table.1.length := ⟨p, hp⟩
  let qf : Fin table.1.length := ⟨q, hq⟩
  have hdistinct : pf ≠ qf := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [pf, qf] at hval
    omega
  have hstep : (booleanFullPhaseStep table).1 =
      some (p, q) := by
    simpa [booleanFullPhasePairShrink] using hselected
  let cell : Fin table.1.length →
      Fin table.1.length → Bool :=
    fun i j => booleanFullPivotPair
      (((p, q), table.1), table.2)
        (i.val, j.val)
  have hflat :=
    (booleanFullPhaseStep_selected_tables
      table (p, q) hstep).2.1
  have hrows :
      (List.replicate table.1.length
        table.1.length).splitLengths
          (booleanFullPhaseStep table).2.2.1 =
        booleanMatrixOfFn cell := by
    rw [hflat]
    exact booleanSquareSplitAllPositions_ofFn
      table.1 (booleanFullPivotPair
        (((p, q), table.1), table.2))
  have houtput :
      (booleanFullPhasePairShrink table).2.1 =
        booleanMatrixOfFn
          (fun i j => cell
            ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
              pf qf hdistinct).symm i).val
            ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
              pf qf hdistinct).symm j).val) := by
    simp only [booleanFullPhasePairShrink]
    rw [hstep]
    simp only [Option.getD_some]
    rw [hrows]
    exact booleanSquareEraseTwo_ofFn
      cell pf qf hdistinct
  rw [houtput]
  apply booleanMatrixOfFn_symmetricTotal
  intro i j
  exact booleanFullPivotPair_symmetric
    (((p, q), table.1), table.2)
    hsymmetric _ _

end SymPlGH.Complexity.Structured
