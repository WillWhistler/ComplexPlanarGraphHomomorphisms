module

public import SymPlGH.Bridge.Rational.RationalGaussianOrderedCoefficientMinor
public import SymPlGH.Complexity.Structured.RationalFirstNonzeroProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows

/-!
# Source-paid inactive right-hand-side test

After a physical Gaussian fold, every row at or beyond the printed
rank is inactive. The column schedule is physically framed, so its
length supplies the index of the augmented right-hand-side column.
This standard-TM2 program drops the first `rank` row frames and tests
that coordinate in each remaining row. It does not trust a binary
row count or iterate on the rank itself.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev Q_rationalGaussianInactiveRHSProgram := ratBitEncoding
abbrev QL_rationalGaussianInactiveRHSProgram := listBitEncoding Q_rationalGaussianInactiveRHSProgram
abbrev QLL_rationalGaussianInactiveRHSProgram := listBitEncoding QL_rationalGaussianInactiveRHSProgram
abbrev N_rationalGaussianInactiveRHSProgram := natBitEncoding
abbrev RationalGaussianInactiveRHSProgram.NL := listBitEncoding N_rationalGaussianInactiveRHSProgram
open RationalGaussianInactiveRHSProgram
abbrev RationalGaussianInactiveRHSProgram.Gaussian := prodBitEncoding N_rationalGaussianInactiveRHSProgram QLL_rationalGaussianInactiveRHSProgram
abbrev Source_rationalGaussianInactiveRHSProgram := inputEncoding Gaussian N_rationalGaussianInactiveRHSProgram

/-- Decide zero for one canonically encoded rational value. -/
noncomputable def rationalZeroProgram :
    Program ℚ Bool Q_rationalGaussianInactiveRHSProgram boolBitEncoding :=
  (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp
    rationalNonzeroProgram

/-- The zero test checks whether a rational is zero. -/
@[simp] theorem rationalZeroProgram_run (value : ℚ) :
    rationalZeroProgram.run value = decide (value = 0) := by
  simp [rationalZeroProgram, rationalNonzeroProgram_run]

/-- Test the augmented last coordinate on every physically present
inactive Gaussian row. The input schedule length is used as the last
coordinate index. -/
noncomputable def rationalGaussianInactiveRHSZeroProgram :
    Program ((ℕ × List (List ℚ)) × List ℕ) Bool
      Source_rationalGaussianInactiveRHSProgram boolBitEncoding := by
  let gaussian := rationalMatrixGaussianSourceFold
    32768 4
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent
  let rank := (projectFirst N_rationalGaussianInactiveRHSProgram QLL_rationalGaussianInactiveRHSProgram).comp gaussian
  let rows := (projectSecond N_rationalGaussianInactiveRHSProgram QLL_rationalGaussianInactiveRHSProgram).comp gaussian
  let inactive := (dropVariableFramedList QL_rationalGaussianInactiveRHSProgram).comp
    (rank.fanout rows)
  let columns := projectSecond Gaussian NL
  let rhsIndex := (lengthFramedList N_rationalGaussianInactiveRHSProgram).comp columns
  let coordinate := selectFramedListGetD Q_rationalGaussianInactiveRHSProgram (0 : ℚ)
  let isZero := rationalZeroProgram.comp coordinate
  let rowTests := retainedWordRow isZero
  exact allBoolFramedListProgram.comp
    (rowTests.comp (rhsIndex.fanout inactive))

/-- The inactive right-hand side test checks that the right-hand sides of the inactive rows vanish. -/
@[simp] theorem rationalGaussianInactiveRHSZeroProgram_run
    (initial : ℕ × List (List ℚ))
    (columns : List ℕ) :
    let output :=
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (initial, columns)
    rationalGaussianInactiveRHSZeroProgram.run
      (initial, columns) =
      ((output.2.drop output.1).map fun row =>
        decide (rationalRowCoordinate row columns.length = 0)).foldl
          (fun all zero => all && zero) true := by
  cases houtput :
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (initial, columns) with
  | mk rank rows =>
      simp [rationalGaussianInactiveRHSZeroProgram,
        rationalRowCoordinate, houtput]
      rfl

private theorem forall_drop_iff_fin
    {α : Type*} (rows : List α) (rank : ℕ)
    (P : α → Prop) :
    (∀ row ∈ rows.drop rank, P row) ↔
      ∀ i : Fin rows.length, rank ≤ i.val → P rows[i.val] := by
  constructor
  · intro h i hi
    let j := i.val - rank
    have hj : j < (rows.drop rank).length := by
      simp only [List.length_drop]
      dsimp only [j]
      omega
    have hp := (List.forall_mem_iff_getElem.mp h) j hj
    rw [List.getElem_drop] at hp
    have heq : rank + j = i.val := by
      dsimp only [j]
      omega
    simpa only [heq] using hp
  · intro h
    rw [List.forall_mem_iff_getElem]
    intro j hj
    let i : Fin rows.length := ⟨rank + j, by
      simp only [List.length_drop] at hj
      omega⟩
    have hp := h i (by dsimp only [i]; omega)
    simpa only [List.getElem_drop] using hp

private theorem forall_drop_iff_getD
    (rows : List (List ℚ)) (rank : ℕ)
    (P : List ℚ → Prop) :
    (∀ row ∈ rows.drop rank, P row) ↔
      ∀ i : ℕ, rank ≤ i → i < rows.length →
        P (rows[i]?.getD []) := by
  rw [forall_drop_iff_fin]
  constructor
  · intro h i hrank hlt
    have hi := h ⟨i, hlt⟩ hrank
    rw [List.getElem?_eq_getElem hlt]
    simpa only [Option.getD_some] using hi
  · intro h i hrank
    have hi := h i.val hrank i.isLt
    rw [List.getElem?_eq_getElem i.isLt] at hi
    simpa only [Option.getD_some] using hi

/-- The physical Boolean test is true exactly when every row from
the printed rank onward has zero augmented right-hand side. -/
theorem rationalGaussianInactiveRHSZeroProgram_eq_true_iff
    (initial : ℕ × List (List ℚ))
    (columns : List ℕ) :
    let output :=
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (initial, columns)
    rationalGaussianInactiveRHSZeroProgram.run
      (initial, columns) = true ↔
      ∀ row : ℕ, output.1 ≤ row → row < output.2.length →
        rationalRowCoordinate
          (output.2[row]?.getD []) columns.length = 0 := by
  dsimp only
  let output :=
    (rationalMatrixGaussianSourceFold
      32768 4
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        (initial, columns)
  rw [rationalGaussianInactiveRHSZeroProgram_run]
  change allBoolFramedListProgram.run
      ((output.2.drop output.1).map fun row =>
        decide (rationalRowCoordinate row columns.length = 0)) =
      true ↔ _
  rw [allBoolFramedListProgram_eq_true_iff,
    List.forall_mem_map]
  simp only [decide_eq_true_eq]
  exact forall_drop_iff_getD output.2 output.1
    (fun row => rationalRowCoordinate row columns.length = 0)

/-- The last coordinate of a canonical augmented row is its supplied
right-hand side. -/
theorem rationalAugmentedRow_rhsCoordinate
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    rationalRowCoordinate
      ((List.ofFn (fun sourceRow : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b sourceRow)))[row.val]?.getD [])
      n = b row := by
  simp only [rationalRowCoordinate, List.getElem?_ofFn]
  rw [dite_eq_left row.isLt]
  simp only [Option.getD_some, List.getElem?_ofFn]
  have hn : n < n + 1 := by omega
  rw [dite_eq_left hn]
  simp only [Option.getD_some]
  simpa only [Fin.last] using
    rationalAugmentedMatrix_last A b row

/-- On a canonical augmented rational system, the physical standard-TM2
zero-tail test accepts exactly when the original system is feasible. -/
theorem rationalGaussianInactiveRHSZeroProgram_feasible_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalGaussianInactiveRHSZeroProgram.run
        ((0, List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)),
          List.range n) = true ↔
      ∃ x : Fin n → ℚ, RationalSystem A b x := by
  obtain ⟨result, hfold, hfeasible, _⟩ :=
    rationalHistoryGaussianOrderedSource_feasible_iff_zeroTail A b
  have hrun := rationalGaussianInactiveRHSZeroProgram_eq_true_iff
    (0, List.ofFn fun row : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b row))
    (List.range n)
  dsimp only at hrun
  rw [hfold] at hrun
  have htail :
      (∀ i : ℕ, A.rank ≤ i →
          i < (List.ofFn fun sourceRow : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs sourceRow)).length →
            rationalRowCoordinate
              ((List.ofFn (fun sourceRow : Fin m =>
                List.ofFn (rationalAugmentedMatrix
                  result.matrix result.rhs sourceRow)))[i]?.getD [])
              (List.range n).length = 0) ↔
        ∀ row : Fin m, A.rank ≤ row.val →
          result.rhs row = 0 := by
    simp only [List.length_ofFn, List.length_range]
    constructor
    · intro h row hrow
      have hi := h row.val hrow row.isLt
      rw [rationalAugmentedRow_rhsCoordinate] at hi
      exact hi
    · intro h i hrank hlt
      let row : Fin m := ⟨i, hlt⟩
      have hr := h row hrank
      change rationalRowCoordinate
        ((List.ofFn (fun sourceRow : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs sourceRow)))[row.val]?.getD [])
        n = 0
      rw [rationalAugmentedRow_rhsCoordinate]
      exact hr
  exact hrun.trans (htail.trans hfeasible.symm)

end SymPlGH.Bridge
