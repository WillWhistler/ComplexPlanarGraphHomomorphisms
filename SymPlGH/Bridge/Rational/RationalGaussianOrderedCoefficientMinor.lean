module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryCoefficientColumns
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedCertificate
public import SymPlGH.Core.Rational.RationalEchelonFeasibility

/-!
# Coefficient minors of the physical ordered Gaussian output

The physical pivot history selects minors of an augmented matrix.
The ordered coefficient schedule restricts every selected column to
the coefficient block, so its nonzero source minor gives a genuine
coefficient-matrix rank lower bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

set_option maxRecDepth 8192

/-- Every ordered coefficient prefix has a physical augmented-source
minor whose selected columns lie strictly below the next cutoff. -/
noncomputable def rationalHistoryGaussianOrderedPrefixColumnBound
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (cutoff : ℕ) (hcutoff : cutoff ≤ n) :
    let output := stateAfter
      (rationalMatrixPivotColumnStepProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
      (0, List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))
      (List.range cutoff)
    RationalPivotMinorColumnBound
      (rationalAugmentedMatrix A b) output.1 cutoff output.2 := by
  induction cutoff with
  | zero =>
      change RationalPivotMinorColumnBound
        (rationalAugmentedMatrix A b) 0 0
        (List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row))
      refine ⟨rationalPivotMinorHistoryInitial
        (rationalAugmentedMatrix A b), ?_⟩
      intro index
      exact Fin.elim0 index
  | succ cutoff ih =>
      have hprevious : cutoff ≤ n := by omega
      let column : Fin (n + 1) := ⟨cutoff, by omega⟩
      have hbound := ih hprevious
      have hstep := hbound.step column rfl
      simpa only [List.range_succ,
        stateAfter_append_singleton] using hstep

/-- The actual fixed-capacity ordered source fold has a nonzero
minor entirely inside its coefficient block. -/
theorem rationalHistoryGaussianOrderedSource_coefficientMinor
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    let output := (rationalMatrixGaussianSourceFold
      32768 4
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((0, List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)),
          List.range n)
    ∃ rows : Fin output.1 → Fin m,
    ∃ columns : Fin output.1 → Fin n,
      (A.submatrix rows columns).det ≠ 0 := by
  have hcolumns : ∀ column ∈ List.range n,
      column < n + 1 := by
    intro column hmem
    have hlt := List.mem_range.mp hmem
    omega
  have hphysical := rationalAugmentedGaussianSourceFold_exact
    A b (List.range n) hcolumns
  rw [foldWords_eq_stateAfter] at hphysical
  have bound := rationalHistoryGaussianOrderedPrefixColumnBound
    A b n le_rfl
  rw [← hphysical] at bound
  let history := bound.history
  let coeffColumns : Fin _ → Fin n := fun index =>
    ⟨(history.pivotColumns index).val, bound.selected index⟩
  have hminor :
      ((rationalAugmentedMatrix A b).submatrix
        history.pivotRows history.pivotColumns).det =
        (A.submatrix history.pivotRows coeffColumns).det := by
    congr 1
    ext row column
    change rationalAugmentedMatrix A b
      (history.pivotRows row) (history.pivotColumns column) =
      A (history.pivotRows row) (coeffColumns column)
    have hcast : (coeffColumns column).castSucc =
        history.pivotColumns column := Fin.ext rfl
    rw [← hcast]
    exact rationalAugmentedMatrix_castSucc A b
      (history.pivotRows row) (coeffColumns column)
  exact ⟨history.pivotRows, coeffColumns,
    hminor ▸ history.prefixNonzero⟩

/-- The pivot counter printed by the physical ordered fold cannot
exceed the rank of the coefficient matrix. -/
theorem rationalHistoryGaussianOrderedSource_pivotCount_le_rank
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ((rationalMatrixGaussianSourceFold
      32768 4
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((0, List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)),
          List.range n)).1 ≤ A.rank := by
  obtain ⟨rows, columns, hminor⟩ :=
    rationalHistoryGaussianOrderedSource_coefficientMinor A b
  have hfull : (A.submatrix rows columns).rank =
      ((rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
            List.range n)).1 := by
    simpa [Matrix.submatrix] using
      (Matrix.linearIndependent_rows_of_det_ne_zero
        hminor).rank_matrix
  have hle := Matrix.rank_submatrix_le A rows columns
  omega

/-- The actual source-paid ordered Gaussian word prints exactly the
coefficient rank, while retaining the original right-hand side. -/
theorem rationalHistoryGaussianOrderedSource_pivotCount_eq_rank
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ((rationalMatrixGaussianSourceFold
      32768 4
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((0, List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)),
          List.range n)).1 = A.rank := by
  obtain ⟨rank, result, hfold, hrank,
    hactiveZero, hmatrixRank, _, _, _⟩ :=
    rationalHistoryGaussianOrderedSource_certificate A b
  have hlower :=
    rationalHistoryGaussianOrderedSource_pivotCount_le_rank A b
  have hprinted :
      ((rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
            List.range n)).1 = rank :=
    congrArg Prod.fst hfold
  rw [hprinted] at hlower
  have hleading := rationalLeadingRows_rank_eq_of_zero_tail
    result.matrix hrank hactiveZero
  have hupper : A.rank ≤ rank := by
    calc
      A.rank = result.matrix.rank := hmatrixRank.symm
      _ = (result.matrix.submatrix
        (Fin.castLE hrank) id).rank := hleading.symm
      _ ≤ rank := Matrix.rank_le_height _
  rw [hprinted]
  exact le_antisymm hlower hupper

/-- The printed ordered Gaussian output decides rational-system
feasibility by its inactive right-hand side. The original right-hand
side is the one encoded in the input word, and the same source-paid
quartic output-size cap holds. -/
theorem rationalHistoryGaussianOrderedSource_feasible_iff_zeroTail
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ∃ result : RationalRowSystem (Fin m) (Fin n),
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
            List.range n) =
        (A.rank,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs row)) ∧
      ((∃ x : Fin n → ℚ, RationalSystem A b x) ↔
        ∀ row : Fin m, A.rank ≤ row.val →
          result.rhs row = 0) ∧
      (prodBitEncoding natBitEncoding
        (listBitEncoding
          (listBitEncoding ratBitEncoding))).size
          (A.rank,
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
    hactiveZero, hmatrixRank, hsolution, _, hcap⟩ :=
    rationalHistoryGaussianOrderedSource_certificate A b
  have hcount : rank = A.rank :=
    (congrArg Prod.fst hfold).symm.trans
      (rationalHistoryGaussianOrderedSource_pivotCount_eq_rank A b)
  have hfeasible := rationalSystem_exists_iff_zero_tail_of_rank
    result.matrix result.rhs hrank hactiveZero
    (hmatrixRank.trans hcount.symm)
  have hsolutions :
      (∃ x : Fin n → ℚ,
          RationalSystem A b x) ↔
        (∃ x : Fin n → ℚ,
          RationalSystem result.matrix result.rhs x) := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (hsolution x).mpr hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (hsolution x).mp hx⟩
  refine ⟨result, ?_, ?_, ?_⟩
  · simpa only [hcount] using hfold
  · simpa only [← hcount] using hsolutions.trans hfeasible
  · simpa only [hcount] using hcap

end SymPlGH.Bridge
