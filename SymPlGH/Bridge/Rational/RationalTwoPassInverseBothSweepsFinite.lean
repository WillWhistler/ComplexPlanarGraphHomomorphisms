module

public import SymPlGH.Bridge.Rational.RationalHistoryColumnFinite
public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold
public import SymPlGH.Complexity.Structured.RationalMatrixColumnSourceProgram
public import SymPlGH.Bridge.Rational.RationalColumnPivotFinite
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnProgram
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Bridge.Rational.RationalAugmentedRowReverseFinite
public import SymPlGH.Bridge.Rational.RationalTwoPassInverseFirstSweepFinite
public import SymPlGH.Bridge.Rational.RationalReverseUnitSweepFinite

/-!
# Two finite sweeps of the inverse tableau

For a nonsingular square matrix, the two source-paid physical sweeps
both produce aligned homogeneous tableaux. The second tableau has
the same kernel as `[M | I]` and a reversed-identity left block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

variable {n : ℕ}

/-- Both physical sweeps have full pivot rank. The second preserves
the initial zero-RHS solution set and has a reversed-identity left
block. -/
theorem rationalTwoPassInverseProgram_bothSweeps_finite
    (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) :
    ∃ first second : RationalRowSystem (Fin n) (Fin (n + n)),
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
            first.matrix first.rhs row)) ∧
      (rationalMatrixGaussianSourceFold
        32768 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0,
            (List.ofFn fun row : Fin n =>
              List.ofFn (rationalAugmentedMatrix
                first.matrix first.rhs row)).reverse),
            (List.range n).reverse) =
        (n, List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix
            second.matrix second.rhs row)) ∧
      first.rhs = 0 ∧
      second.rhs = 0 ∧
      (∀ row column : Fin n,
        second.matrix row (Fin.castAdd n column) =
          if column = Fin.rev row then 1 else 0) ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem second.matrix 0 x ↔
          RationalSystem (rationalInverseTableau M 1) 0 x) := by
  obtain ⟨first, hfirst, hfirstZero,
      hupper, _, _, hfirstSolutions⟩ :=
    rationalTwoPassInverseProgram_firstSweep_fullRank M hdet
  let reversed := first.matrix.submatrix Fin.rev id
  have hinitial : RationalReverseUnitStaircase
      reversed 0 :=
    rationalReverseUnitStaircase_initial
      first.matrix hupper
  obtain ⟨second, hsecond, hanti,
      hsecondSolutions⟩ :=
    rationalHistoryGaussianReverse_full
      reversed (0 : Fin n → ℚ) hinitial
  have hsecondZero : second.rhs = 0 := by
    funext row
    have hx : RationalSystem reversed 0
        (0 : Fin (n + n) → ℚ) := by
      intro readRow
      simp [rationalRowDot]
    have hresult := (hsecondSolutions 0).mpr hx row
    simpa [RationalSystem, rationalRowDot] using hresult.symm
  refine ⟨first, second, hfirst, ?_,
    hfirstZero, hsecondZero, hanti, ?_⟩
  · have hreverseZero :
        (0 : Fin n → ℚ) ∘ Fin.rev = 0 := by
      funext row
      rfl
    rw [rationalAugmentedRows_reverse_finite,
      hfirstZero, hreverseZero]
    exact hsecond
  · intro x
    have hsecond' : RationalSystem second.matrix 0 x ↔
        RationalSystem reversed 0 x := by
      simpa only [hsecondZero] using hsecondSolutions x
    exact hsecond'.trans
      ((rationalSystem_rowReverse_iff
        first.matrix (0 : Fin n → ℚ) x).trans
        (hfirstSolutions x))

/-- The complete physical program prints the right-block slice of
the second finite tableau, in the original row order. -/
theorem rationalTwoPassInverseProgram_output_finite
    (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) :
    ∃ second : RationalRowSystem (Fin n) (Fin (n + n)),
      (rationalTwoPassInverseProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (List.ofFn fun row : Fin n => List.ofFn (M row)) =
        (List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix
            second.matrix second.rhs row)).reverse.map
          (fun row => (row.drop n).take n) ∧
      second.rhs = 0 ∧
      (∀ row column : Fin n,
        second.matrix row (Fin.castAdd n column) =
          if column = Fin.rev row then 1 else 0) ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem second.matrix 0 x ↔
          RationalSystem (rationalInverseTableau M 1) 0 x) := by
  obtain ⟨first, second, hfirst, hsecond,
      hfirstZero, hsecondZero, hanti, hsolutions⟩ :=
    rationalTwoPassInverseProgram_bothSweeps_finite M hdet
  refine ⟨second, ?_, hsecondZero, hanti, hsolutions⟩
  have hrun := rationalTwoPassInverseProgram_run
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent
    (List.ofFn fun row : Fin n => List.ofFn (M row))
  simp only [List.length_ofFn] at hrun
  have hmarkers :
      (List.ofFn fun row : Fin n => List.ofFn (M row)).map
          (fun _ => ()) =
        List.ofFn fun _ : Fin n => () := by
    rw [List.map_ofFn]
  rw [hmarkers] at hrun
  have hwithZero :
      rationalAugmentedRowsProgram.run
          (rationalIdentityAugmentedRowsProgram.run
            (List.ofFn fun row : Fin n => List.ofFn (M row),
              List.ofFn fun _ : Fin n => ()),
            (rationalIdentityAugmentedRowsProgram.run
              (List.ofFn fun row : Fin n => List.ofFn (M row),
                List.ofFn fun _ : Fin n => ())).map
                  (fun _ => (0 : ℚ))) =
        List.ofFn fun row : Fin n =>
          List.ofFn (rationalAugmentedMatrix
            (rationalInverseTableau M 1)
            (0 : Fin n → ℚ) row) := by
    rw [← rationalZeroRightHandSidesProgram_run]
    exact rationalTwoPassInverseProgram_source_finite M
  rw [hwithZero, hfirst] at hrun
  rw [hsecond] at hrun
  exact hrun

/-- Dropping the first `n` coefficients and taking the next `n`
recovers the right block, excluding the final RHS entry. -/
theorem rationalAugmentedInverseTableau_rightBlockWord
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (b : Fin n → ℚ) (row : Fin n) :
    ((List.ofFn (rationalAugmentedMatrix A b row)).drop n).take n =
      List.ofFn ((A.submatrix id (Fin.natAdd n)) row) := by
  have hword :
      List.ofFn (A row) =
        List.ofFn ((A.submatrix id (Fin.castAdd n)) row) ++
          List.ofFn ((A.submatrix id (Fin.natAdd n)) row) := by
    calc
      List.ofFn (A row) =
          List.ofFn (rationalInverseTableau
            (A.submatrix id (Fin.castAdd n))
            (A.submatrix id (Fin.natAdd n)) row) := by
              rw [rationalInverseTableau_split]
      _ = _ := rationalInverseTableau_rowWord _ _ row
  conv_lhs =>
    rw [List.ofFn_succ']
  simp only [rationalAugmentedMatrix_castSucc,
    rationalAugmentedMatrix_last]
  rw [hword]
  simp

/-- The printed output is a finite square matrix: the right block
of the second tableau, with the physical final row reversal. -/
theorem rationalTwoPassInverseProgram_output_matrix_finite
    (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) :
    ∃ second : RationalRowSystem (Fin n) (Fin (n + n)),
      (rationalTwoPassInverseProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (List.ofFn fun row : Fin n => List.ofFn (M row)) =
        (List.ofFn fun row : Fin n =>
          List.ofFn
            ((second.matrix.submatrix
              Fin.rev (Fin.natAdd n)) row)) ∧
      second.rhs = 0 ∧
      (∀ row column : Fin n,
        second.matrix row (Fin.castAdd n column) =
          if column = Fin.rev row then 1 else 0) ∧
      (∀ x : Fin (n + n) → ℚ,
        RationalSystem second.matrix 0 x ↔
          RationalSystem (rationalInverseTableau M 1) 0 x) := by
  obtain ⟨second, hraw, hzero, hanti,
      hsolutions⟩ :=
    rationalTwoPassInverseProgram_output_finite M hdet
  refine ⟨second, ?_, hzero, hanti, hsolutions⟩
  rw [hraw, reverse_of_fn_rev, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  change
    ((List.ofFn (rationalAugmentedMatrix
      second.matrix second.rhs (Fin.rev row))).drop n).take n =
      List.ofFn ((second.matrix.submatrix id
        (Fin.natAdd n)) (Fin.rev row))
  exact rationalAugmentedInverseTableau_rightBlockWord
    second.matrix second.rhs (Fin.rev row)

/-- The two-pass output's underlying right block is nonsingular;
both tableau blocks still satisfy the inverse relation. -/
theorem rationalTwoPassInverseProgram_blockInvariant_finite
    (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) :
    ∃ second : RationalRowSystem (Fin n) (Fin (n + n)),
      (rationalTwoPassInverseProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (List.ofFn fun row : Fin n => List.ofFn (M row)) =
        (List.ofFn fun row : Fin n =>
          List.ofFn ((second.matrix.submatrix
            Fin.rev (Fin.natAdd n)) row)) ∧
      RationalInverseRowRelation M
        (second.matrix.submatrix id (Fin.castAdd n))
        (second.matrix.submatrix id (Fin.natAdd n)) ∧
      (second.matrix.submatrix id (Fin.castAdd n)).det ≠ 0 ∧
      (second.matrix.submatrix id (Fin.natAdd n)).det ≠ 0 ∧
      (∀ row column : Fin n,
        second.matrix row (Fin.castAdd n column) =
          if column = Fin.rev row then 1 else 0) := by
  obtain ⟨second, houtput, _, hanti,
      hsolutions⟩ :=
    rationalTwoPassInverseProgram_output_matrix_finite M hdet
  let left := second.matrix.submatrix id (Fin.castAdd n)
  let right := second.matrix.submatrix id (Fin.natAdd n)
  have htableau : ∀ x : Fin (n + n) → ℚ,
      RationalSystem (rationalInverseTableau left right) 0 x ↔
        RationalSystem (rationalInverseTableau M 1) 0 x := by
    intro x
    simpa only [left, right,
      rationalInverseTableau_split] using hsolutions x
  exact ⟨second, houtput,
    rationalInverseRowRelation_of_solution_equiv
      M left right htableau,
    rationalInverseTableau_left_det_ne_zero
      M left right hdet htableau,
    rationalInverseTableau_right_det_ne_zero
      M left right htableau, hanti⟩

/-- On a nonsingular rational square matrix, the complete physical
two-pass program prints the exact inverse matrix row by row. -/
theorem rationalTwoPassInverseProgram_inverse_finite
    (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) :
    (rationalTwoPassInverseProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        (List.ofFn fun row : Fin n => List.ofFn (M row)) =
      List.ofFn fun row : Fin n =>
        List.ofFn (M⁻¹ row) := by
  obtain ⟨second, houtput, hrelation, _, _, hanti⟩ :=
    rationalTwoPassInverseProgram_blockInvariant_finite M hdet
  have hleft :
      second.matrix.submatrix Fin.rev (Fin.castAdd n) =
        (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext row column
    change second.matrix (Fin.rev row)
      (Fin.castAdd n column) = _
    rw [hanti (Fin.rev row) column]
    simp [Matrix.one_apply, eq_comm]
  have hreindexed := rationalInverseRowRelation_reindex
    M (second.matrix.submatrix id (Fin.castAdd n))
      (second.matrix.submatrix id (Fin.natAdd n))
      Fin.rev hrelation
  have hrelation' : RationalInverseRowRelation M 1
      (second.matrix.submatrix Fin.rev (Fin.natAdd n)) := by
    change RationalInverseRowRelation M
      (second.matrix.submatrix Fin.rev (Fin.castAdd n))
      (second.matrix.submatrix Fin.rev (Fin.natAdd n)) at hreindexed
    rw [hleft] at hreindexed
    exact hreindexed
  have hright :
      second.matrix.submatrix Fin.rev (Fin.natAdd n) =
        M⁻¹ :=
    rationalInverseRowRelation_finish
      M _ hdet hrelation'
  simpa only [hright] using houtput

end SymPlGH.Bridge
