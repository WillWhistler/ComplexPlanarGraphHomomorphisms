module

public import SymPlGH.Complexity.Structured.RationalTwoPassInverseProgram
public import SymPlGH.Bridge.Rational.RationalIdentityAugmentedRowsFinite
public import SymPlGH.Bridge.Rational.RationalAugmentedRowsFinite
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedFold
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryOuterCap
public import SymPlGH.Core.Rational.RationalInverseTableauKernel

/-!
# Finite source and first sweep of the inverse tableau

The physical first-pass source is the rational zero-RHS system with
all `2n` columns of `[M | I]` in its coefficient matrix. The
source-paid Gaussian theorem therefore applies to its first `n`
coefficient columns. Homogeneity keeps the resulting right-hand
side zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {n : ℕ}
variable (M : Matrix (Fin n) (Fin n) ℚ)

/-- The machine's physically printed first-pass source is the
canonical zero-RHS augmented inverse tableau. -/
theorem rationalTwoPassInverseProgram_source_finite :
    rationalAugmentedRowsProgram.run
        (rationalIdentityAugmentedRowsProgram.run
          (List.ofFn fun row : Fin n => List.ofFn (M row),
            List.ofFn fun _ : Fin n => ()),
          rationalZeroRightHandSidesProgram.run
            (rationalIdentityAugmentedRowsProgram.run
              (List.ofFn fun row : Fin n => List.ofFn (M row),
                List.ofFn fun _ : Fin n => ()))) =
      List.ofFn fun row : Fin n =>
        List.ofFn (rationalAugmentedMatrix
          (rationalInverseTableau M 1) (0 : Fin n → ℚ) row) := by
  rw [rationalIdentityAugmentedRowsProgram_tableau_finite,
    rationalZeroRightHandSidesProgram_run]
  simp only [List.map_ofFn, Function.comp_def]
  exact rationalAugmentedRowsProgram_finite
    (rationalInverseTableau M 1) (0 : Fin n → ℚ)

/-- The first source-paid sweep is an aligned zero-RHS rational
system, equivalent to the initial inverse tableau, and has cleared
the first `n` columns below its active row. -/
theorem rationalTwoPassInverseProgram_firstSweep_finite :
    ∃ rank : ℕ,
    ∃ result : RationalRowSystem (Fin n) (Fin (n + n)),
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin n =>
            List.ofFn (rationalAugmentedMatrix
              (rationalInverseTableau M 1)
              (0 : Fin n → ℚ) row)),
            List.range n) =
        (rank, List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs row)) ∧
      rank ≤ n ∧
      (rank = n →
        RationalUnitUpperPrefix result.matrix n) ∧
      RationalActivePrefixZero result.matrix rank n ∧
      result.matrix.rank =
        (rationalInverseTableau M 1).rank ∧
      result.rhs = 0 ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem (rationalInverseTableau M 1) 0 x) := by
  let A := rationalInverseTableau M 1
  obtain ⟨rank, result, hfold, hrank, _, hUpper, hcleared,
      hmatrixRank, hsolution⟩ :=
    rationalHistoryGaussianOrdered_prefix
      A (0 : Fin n → ℚ) n (by omega)
  have hcolumns : ∀ column ∈ List.range n,
      column < n + n + 1 := by
    intro column hcolumn
    have hlt := List.mem_range.mp hcolumn
    omega
  have hsource := rationalAugmentedGaussianSourceFold_exact
    A (0 : Fin n → ℚ) (List.range n) hcolumns
  rw [foldWords_eq_stateAfter] at hsource
  have hzero : result.rhs = 0 := by
    funext row
    have hx : RationalSystem A 0 (0 : Fin (n + n) → ℚ) := by
      intro readRow
      simp [rationalRowDot]
    have hresult := (hsolution 0).mpr hx row
    simpa [RationalSystem, rationalRowDot] using hresult.symm
  refine ⟨rank, result, ?_, hrank, hUpper, hcleared,
    hmatrixRank, hzero, hsolution⟩
  exact hsource.trans hfold

/-- For nonsingular `M`, the first sweep makes a pivot in every one
of its `n` scheduled columns. Its printed tableau remains homogeneous
and its two blocks obey the inverse relation. -/
theorem rationalTwoPassInverseProgram_firstSweep_fullRank
    (hdet : M.det ≠ 0) :
    ∃ result : RationalRowSystem (Fin n) (Fin (n + n)),
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin n =>
            List.ofFn (rationalAugmentedMatrix
              (rationalInverseTableau M 1)
              (0 : Fin n → ℚ) row)),
            List.range n) =
        (n, List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs row)) ∧
      result.rhs = 0 ∧
      RationalUnitUpperPrefix result.matrix n ∧
      RationalInverseRowRelation M
        (result.matrix.submatrix id (Fin.castAdd n))
        (result.matrix.submatrix id (Fin.natAdd n)) ∧
      (result.matrix.submatrix id (Fin.castAdd n)).det ≠ 0 ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem result.matrix 0 x ↔
          RationalSystem (rationalInverseTableau M 1) 0 x) := by
  obtain ⟨rank, result, hprinted, hrank, hUpper, hcleared,
      _, hzero, hsolutions⟩ :=
    rationalTwoPassInverseProgram_firstSweep_finite M
  let left := result.matrix.submatrix id (Fin.castAdd n)
  let right := result.matrix.submatrix id (Fin.natAdd n)
  have hsplit : result.matrix =
      rationalInverseTableau left right :=
    (rationalInverseTableau_split result.matrix).symm
  have htableau : ∀ x : Fin (n + n) → ℚ,
      RationalSystem (rationalInverseTableau left right) 0 x ↔
        RationalSystem (rationalInverseTableau M 1) 0 x := by
    intro x
    simpa only [hsplit, hzero] using hsolutions x
  have hleftDet : left.det ≠ 0 :=
    rationalInverseTableau_left_det_ne_zero
      M left right hdet htableau
  have hleftZero : ∀ row : Fin n,
      rank ≤ row.val →
        ∀ column : Fin n, left row column = 0 := by
    intro row hrow column
    exact hcleared (Fin.castAdd n column)
      (by simpa only [Fin.val_castAdd] using column.isLt)
      row hrow
  have hfull : rank = n :=
    rationalInverse_rank_eq_of_zero_tail
      left rank hrank hleftDet hleftZero
  refine ⟨result, ?_, hzero, hUpper hfull,
    ?_, hleftDet, ?_⟩
  · simpa only [hfull] using hprinted
  · exact rationalInverseRowRelation_of_solution_equiv
      M left right htableau
  · intro x
    simpa only [hzero] using hsolutions x

end SymPlGH.Bridge
