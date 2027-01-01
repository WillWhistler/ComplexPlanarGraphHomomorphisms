module

public import SymPlGH.Bridge.Rational.RationalGaussianOrderedFold

/-!
# Source-paid ordered Gaussian echelon certificate

The actual source-paid Gaussian machine on the complete ordered
coefficient schedule prints an aligned rational system with exactly
the input solutions and coefficient-matrix rank. Every coefficient
in each active row is zero.
An active row with nonzero right-hand side therefore certifies
inconsistency of the original system.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- A zero-coefficient row with a nonzero right-hand side rules out
every rational solution. -/
theorem rationalZeroCoefficientRow_inconsistent
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m)
    (hzero : ∀ column : Fin n, A row column = 0)
    (hrhs : b row ≠ 0) :
    ∀ x : Fin n → ℚ, ¬ RationalSystem A b x := by
  intro x hsolution
  have hrow := hsolution row
  have hdot : rationalRowDot A x row = 0 := by
    simp [rationalRowDot, hzero]
  exact hrhs (hrow ▸ hdot)

/-- The complete physical source-paid Gaussian word preserves the
original affine solutions and coefficient rank, with the same quartic
source-word cap and sound contradictory-row criterion. -/
theorem rationalHistoryGaussianOrderedSource_certificate
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ∃ rank : ℕ,
    ∃ result : RationalRowSystem (Fin m) (Fin n),
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0,
            List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)),
            List.range n) =
        (rank,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs row)) ∧
      rank ≤ m ∧
      (∀ row : Fin m, rank ≤ row.val →
        ∀ column : Fin n,
          result.matrix row column = 0) ∧
      result.matrix.rank = A.rank ∧
      (∀ x : Fin n → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem A b x) ∧
      (∀ row : Fin m, rank ≤ row.val →
        result.rhs row ≠ 0 →
        ∀ x : Fin n → ℚ,
          ¬ RationalSystem A b x) ∧
      (prodBitEncoding natBitEncoding
        (listBitEncoding
          (listBitEncoding ratBitEncoding))).size
        (rank,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs row)) ≤
        32768 *
          ((inputEncoding
            (prodBitEncoding natBitEncoding
              (listBitEncoding
                (listBitEncoding ratBitEncoding)))
            natBitEncoding).size
              ((0,
                List.ofFn fun row : Fin m =>
                  List.ofFn (rationalAugmentedMatrix A b row)),
                List.range n) + 1) ^ 4 := by
  obtain ⟨rank, result, hfold, hrank,
    hactiveZero, hmatrixRank, hsolution⟩ :=
    rationalHistoryGaussianOrdered_finite A b
  have hcolumns : ∀ column ∈ List.range n,
      column < n + 1 := by
    intro column hmem
    have hlt : column < n := List.mem_range.mp hmem
    omega
  have hprinted :=
    rationalAugmentedGaussianSourceFold_exact
      A b (List.range n) hcolumns
  have hbit :=
    rationalAugmentedGaussian_outerPrefix_sourceCap
      A b (List.range n) (List.range n) hcolumns
  have hbit' :
      (prodBitEncoding natBitEncoding
        (listBitEncoding
          (listBitEncoding ratBitEncoding))).size
          (rank,
            List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix
                result.matrix result.rhs row)) ≤
        32768 *
          ((inputEncoding
            (prodBitEncoding natBitEncoding
              (listBitEncoding
                (listBitEncoding ratBitEncoding)))
            natBitEncoding).size
              ((0,
                List.ofFn fun row : Fin m =>
                  List.ofFn (rationalAugmentedMatrix A b row)),
                List.range n) + 1) ^ 4 := by
    change (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
        (foldWords
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
          ((0,
            List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)),
            List.range n)) ≤ _ at hbit
    rw [hfold] at hbit
    exact hbit
  refine ⟨rank, result, ?_, hrank,
    hactiveZero, hmatrixRank, hsolution, ?_, hbit'⟩
  · exact hprinted.trans hfold
  · intro row hrow hrhs x hx
    exact rationalZeroCoefficientRow_inconsistent
      result.matrix result.rhs row
      (hactiveZero row hrow) hrhs x
      ((hsolution x).mpr hx)

end SymPlGH.Bridge
