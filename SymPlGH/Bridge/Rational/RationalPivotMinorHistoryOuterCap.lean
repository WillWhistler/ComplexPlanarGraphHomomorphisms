module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryStepInactive
public import SymPlGH.Bridge.Rational.RationalGaussianSourceWordCap

/-!
# Source-paid outer Gaussian column prefixes

Every complete column prefix of the physical rank-carrying Gaussian
fold has a selected-minor history and a uniform inactive-row envelope.
The rank bound comes from the rank-carrying program. Together these
give the fixed quartic cap printed from the complete input word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- A history and inactive envelope give a state bound for every
complete outer column prefix, relative to the original matrix word. -/
theorem RationalPivotMinorHistory.columnFold_stateBitSize_le
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (hrank : rank ≤ m)
    (hold : history.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
          1) ^ 2) + 3))
    (columns : List ℕ)
    (hcolumns : ∀ column ∈ columns, column < n + 1) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
      (foldWords
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        ((rank, rows), columns)) ≤
      32768 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix
                A b sourceRow)) + 1) ^ 4 := by
  let output := foldWords
    (rationalMatrixPivotColumnStepProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
    ((rank, rows), columns)
  have houtput : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) output.1 output.2 :=
    history.columnFold columns hcolumns
  have houtputRank : output.1 ≤ m :=
    history.columnFold_rank_le hrank columns hcolumns
  have houtputInactive : houtput.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
          1) ^ 2) + 3) :=
    history.columnFold_inactiveBound A b hold columns hcolumns
  exact houtput.stateBitSize_le_of_inactiveEnvelope
    A b output.2 houtputRank houtputInactive

/-- The fixed quartic matrix bound is paid for by the complete public
Gaussian source word, including its column schedule. -/
theorem rationalAugmentedGaussian_outerPrefix_sourceCap
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (columns consumed : List ℕ)
    (hconsumed : ∀ column ∈ consumed, column < n + 1) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
      (stateAfter
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        (0, List.ofFn fun sourceRow : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b sourceRow))
        consumed) ≤
      32768 *
        ((inputEncoding
          (prodBitEncoding natBitEncoding
            (listBitEncoding
              (listBitEncoding ratBitEncoding)))
          natBitEncoding).size
            ((0, List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix
                A b sourceRow)), columns) + 1) ^ 4 := by
  let sourceRows : List (List ℚ) :=
    List.ofFn fun sourceRow : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b sourceRow)
  let initialHistory :=
    rationalPivotMinorHistoryInitial (rationalAugmentedMatrix A b)
  have hinactive : initialHistory.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            sourceRows + 1) ^ 2) + 3) := by
    intro row hrow
    omega
  have hmatrix :
      (prodBitEncoding natBitEncoding
        (listBitEncoding
          (listBitEncoding ratBitEncoding))).size
        (foldWords
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
          ((0, sourceRows), consumed)) ≤
        32768 *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size
              sourceRows + 1) ^ 4 :=
    initialHistory.columnFold_stateBitSize_le
      A b (Nat.zero_le m) hinactive consumed hconsumed
  change (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
        (foldWords
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
          ((0, sourceRows), consumed)) ≤ _
  exact rationalGaussianMatrixCap_le_sourceCap
    0 sourceRows columns
      (foldWords
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        ((0, sourceRows), consumed)) hmatrix

/-- The source-paid Gaussian machine equals the ordinary physical
column fold on every in-range augmented-matrix schedule. -/
theorem rationalAugmentedGaussianSourceFold_exact
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (columns : List ℕ)
    (hcolumns : ∀ column ∈ columns, column < n + 1) :
    (rationalMatrixGaussianSourceFold
      32768 4
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((0, List.ofFn fun sourceRow : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b sourceRow)), columns) =
      foldWords
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        ((0, List.ofFn fun sourceRow : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b sourceRow)), columns) := by
  apply rationalMatrixGaussianSourceFold_exact
  intro consumed remaining hsplit
  have hconsumed : ∀ column ∈ consumed, column < n + 1 := by
    intro column hmem
    exact hcolumns column (by rw [hsplit]; simp [hmem])
  exact rationalAugmentedGaussian_outerPrefix_sourceCap
    A b columns consumed hconsumed

end SymPlGH.Bridge
