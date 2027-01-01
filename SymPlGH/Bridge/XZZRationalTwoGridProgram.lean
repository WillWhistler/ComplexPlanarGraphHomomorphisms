module

public import SymPlGH.Bridge.XZZRationalInterpolationProgram
public import SymPlGH.Complexity.Structured.RationalRowOperationProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Paid two-grid rational interpolation arithmetic

XZZ Lemma 5 uses a row-major Kronecker grid of two independently
printed interpolation matrices. This standard-TM2 machine multiplies
every pair of rational entries with physical list frames at each
loop. The graph reduction must identify its two endpoint grids and
oracle answers with these printed rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Kronecker

abbrev Q_xZZRationalTwoGridProgram := ratBitEncoding
abbrev QL_xZZRationalTwoGridProgram := listBitEncoding Q_xZZRationalTwoGridProgram
abbrev QLL_xZZRationalTwoGridProgram := listBitEncoding QL_xZZRationalTwoGridProgram
abbrev XZZRationalTwoGridProgram.Q3 := prodBitEncoding (prodBitEncoding Q_xZZRationalTwoGridProgram Q_xZZRationalTwoGridProgram) Q_xZZRationalTwoGridProgram
open XZZRationalTwoGridProgram
abbrev U_xZZRationalTwoGridProgram := listBitEncoding unitBitEncoding
abbrev XZZRationalTwoGridProgram.U3 := prodBitEncoding (prodBitEncoding U_xZZRationalTwoGridProgram U_xZZRationalTwoGridProgram) U_xZZRationalTwoGridProgram
abbrev XZZRationalTwoGridProgram.GridInput :=
  prodBitEncoding (listBitEncoding U3) (listBitEncoding Q3)
abbrev XZZRationalTwoGridProgram.PairInput := prodBitEncoding GridInput GridInput
abbrev XZZRationalTwoGridProgram.InterpolationInput :=
  prodBitEncoding PairInput QL_xZZRationalTwoGridProgram

/-- One row of the Kronecker grid: the left row is retained while
every entry scales the complete right row. -/
noncomputable def xzzRationalKroneckerRowProgram :
    Program (List ℚ × List ℚ) (List ℚ)
      (prodBitEncoding QL_xZZRationalTwoGridProgram QL_xZZRationalTwoGridProgram) QL_xZZRationalTwoGridProgram := by
  let scaled : Program (List ℚ × ℚ) (List ℚ)
      (prodBitEncoding QL_xZZRationalTwoGridProgram Q_xZZRationalTwoGridProgram) QL_xZZRationalTwoGridProgram :=
    rationalListScaleProgram.comp (swapProduct QL_xZZRationalTwoGridProgram Q_xZZRationalTwoGridProgram)
  exact ((flattenFramedList Q_xZZRationalTwoGridProgram).comp
    (retainedWordRow scaled)).comp (swapProduct QL_xZZRationalTwoGridProgram QL_xZZRationalTwoGridProgram)

/-- The Kronecker row program forms the Kronecker product of two rows. -/
@[simp] theorem xzzRationalKroneckerRowProgram_run
    (left right : List ℚ) :
    xzzRationalKroneckerRowProgram.run (left, right) =
      left.flatMap fun scalar =>
        right.map (scalar * ·) := by
  simp [xzzRationalKroneckerRowProgram,
    List.flatMap_def]

/-- Print all row-major rows of a pair of rational square matrices.
The machine is total on malformed or nonsquare inputs as well. -/
noncomputable def xzzRationalKroneckerRowsProgram :
    Program (List (List ℚ) × List (List ℚ))
      (List (List ℚ)) (prodBitEncoding QLL_xZZRationalTwoGridProgram QLL_xZZRationalTwoGridProgram) QLL_xZZRationalTwoGridProgram := by
  let oneLeftRow : Program (List ℚ × List (List ℚ))
      (List (List ℚ)) (prodBitEncoding QL_xZZRationalTwoGridProgram QLL_xZZRationalTwoGridProgram) QLL_xZZRationalTwoGridProgram :=
    retainedWordRow xzzRationalKroneckerRowProgram
  let oneLeftRowSwapped :
      Program (List (List ℚ) × List ℚ)
        (List (List ℚ)) (prodBitEncoding QLL_xZZRationalTwoGridProgram QL_xZZRationalTwoGridProgram) QLL_xZZRationalTwoGridProgram :=
    oneLeftRow.comp (swapProduct QLL_xZZRationalTwoGridProgram QL_xZZRationalTwoGridProgram)
  exact ((flattenFramedList QL_xZZRationalTwoGridProgram).comp
    (retainedWordRow oneLeftRowSwapped)).comp
      (swapProduct QLL_xZZRationalTwoGridProgram QLL_xZZRationalTwoGridProgram)

/-- The Kronecker rows program forms the Kronecker product of two matrices. -/
@[simp] theorem xzzRationalKroneckerRowsProgram_run
    (left right : List (List ℚ)) :
    xzzRationalKroneckerRowsProgram.run (left, right) =
      left.flatMap fun leftRow =>
        right.map fun rightRow =>
          leftRow.flatMap fun scalar =>
            rightRow.map (scalar * ·) := by
  simp [xzzRationalKroneckerRowsProgram,
    List.flatMap_def]

/-- The same row-major grid as a finite square matrix. -/
def xzzRationalKroneckerFlatMatrix
    {r s : ℕ}
    (first : Matrix (Fin r) (Fin r) ℚ)
    (second : Matrix (Fin s) (Fin s) ℚ) :
    Matrix (Fin (r * s)) (Fin (r * s)) ℚ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (first ⊗ₖ second)

/-- The Kronecker product of two invertible matrices is invertible. -/
theorem xzzRationalKroneckerFlatMatrix_det_ne_zero
    {r s : ℕ}
    (first : Matrix (Fin r) (Fin r) ℚ)
    (second : Matrix (Fin s) (Fin s) ℚ)
    (hfirst : first.det ≠ 0)
    (hsecond : second.det ≠ 0) :
    (xzzRationalKroneckerFlatMatrix first second).det ≠ 0 := by
  simpa [xzzRationalKroneckerFlatMatrix,
    Matrix.det_reindex_self, Matrix.det_kronecker] using
      mul_ne_zero (pow_ne_zero _ hfirst)
        (pow_ne_zero _ hsecond)

private theorem ofFn_product_flatten
    {α : Type*} {r s : ℕ}
    (f : Fin r × Fin s → α) :
    List.ofFn (fun i : Fin (r * s) =>
        f (finProdFinEquiv.symm i)) =
      (List.ofFn fun i : Fin r =>
        List.ofFn fun j : Fin s => f (i, j)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext i
  apply List.ofFn_inj.mpr
  funext j
  congr 1
  have hindex :
      (⟨i.val * s + j.val,
        by
          calc
            i.val * s + j.val < (i.val + 1) * s := by
              simp [Nat.add_mul, j.isLt]
            _ ≤ r * s := Nat.mul_le_mul_right s i.isLt⟩ :
        Fin (r * s)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [hindex, Equiv.symm_apply_apply]

/-- The flattened Kronecker product has entry `first i k * second j l` at the flattened pairs `(i,
    j)` and `(k, l)`. -/
@[simp] theorem xzzRationalKroneckerFlatMatrix_apply_pair
    {r s : ℕ}
    (first : Matrix (Fin r) (Fin r) ℚ)
    (second : Matrix (Fin s) (Fin s) ℚ)
    (i k : Fin r) (j l : Fin s) :
    xzzRationalKroneckerFlatMatrix first second
        (finProdFinEquiv (i, j))
        (finProdFinEquiv (k, l)) =
      first i k * second j l := by
  simp [xzzRationalKroneckerFlatMatrix,
    Matrix.reindex_apply]

/-- The paid nested-list printer has exactly the finite row and
column order used by the flattened Kronecker matrix. -/
theorem xzzRationalKroneckerRowsProgram_finite
    {r s : ℕ}
    (first : Matrix (Fin r) (Fin r) ℚ)
    (second : Matrix (Fin s) (Fin s) ℚ) :
    xzzRationalKroneckerRowsProgram.run
        (List.ofFn fun i : Fin r => List.ofFn (first i),
         List.ofFn fun j : Fin s => List.ofFn (second j)) =
      List.ofFn fun i : Fin (r * s) =>
        List.ofFn (xzzRationalKroneckerFlatMatrix
          first second i) := by
  let row : Fin r × Fin s → List ℚ := fun pair =>
    List.ofFn (xzzRationalKroneckerFlatMatrix
      first second (finProdFinEquiv pair))
  have hrhs :
      (List.ofFn fun i : Fin (r * s) =>
        List.ofFn (xzzRationalKroneckerFlatMatrix
          first second i)) =
        (List.ofFn fun i : Fin r =>
          List.ofFn fun j : Fin s => row (i, j)).flatten := by
    simpa only [row, Equiv.apply_symm_apply] using
      (ofFn_product_flatten row)
  rw [hrhs, xzzRationalKroneckerRowsProgram_run]
  simp only [List.flatMap_def, List.map_ofFn,
    Function.comp_def]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext i
  apply List.ofFn_inj.mpr
  funext j
  change (List.ofFn fun k : Fin r =>
      List.ofFn fun l : Fin s =>
        first i k * second j l).flatten = row (i, j)
  rw [← ofFn_product_flatten
    (f := fun pair : Fin r × Fin s =>
      first i pair.1 * second j pair.2)]
  apply List.ofFn_inj.mpr
  funext index
  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply index]
  rcases finProdFinEquiv.symm index with ⟨k, l⟩
  simp

/-- Compute and solve the complete two-parameter interpolation grid.
Both exponent schedules and endpoint rows are physically supplied;
the right-hand side is the oracle answer row. -/
noncomputable def xzzRationalTwoGridInterpolationProgram :
    Program
      (((List ((List Unit × List Unit) × List Unit) ×
          List ((ℚ × ℚ) × ℚ)) ×
        (List ((List Unit × List Unit) × List Unit) ×
          List ((ℚ × ℚ) × ℚ))) × List ℚ)
      (List ℚ) InterpolationInput QL_xZZRationalTwoGridProgram := by
  let source := projectFirst PairInput QL_xZZRationalTwoGridProgram
  let answers := projectSecond PairInput QL_xZZRationalTwoGridProgram
  let matrices :=
    (xzzRationalMonomialMatrixProgram.parallel
      xzzRationalMonomialMatrixProgram).comp source
  let grid := xzzRationalKroneckerRowsProgram.comp matrices
  exact xzzRationalSquareSolveProgram.comp
    (grid.fanout answers)

/-- The two-grid interpolation program solves the square system whose rows are the Kronecker
    products of the rows of the two monomial matrices, with the given answers. -/
@[simp] theorem xzzRationalTwoGridInterpolationProgram_run
    (firstExponents secondExponents :
      List ((List Unit × List Unit) × List Unit))
    (firstValues secondValues : List ((ℚ × ℚ) × ℚ))
    (answers : List ℚ) :
    xzzRationalTwoGridInterpolationProgram.run
        (((firstExponents, firstValues),
          (secondExponents, secondValues)), answers) =
      xzzRationalSquareSolveProgram.run
        (xzzRationalKroneckerRowsProgram.run
          (xzzRationalMonomialMatrixProgram.run
            (firstExponents, firstValues),
           xzzRationalMonomialMatrixProgram.run
            (secondExponents, secondValues)),
          answers) := by
  simp [xzzRationalTwoGridInterpolationProgram]

/-- Once graph arithmetic identifies the printed rows with its
nonsingular two-grid coefficient matrix, the paid readout recovers
every coefficient exactly. -/
theorem xzzRationalTwoGridInterpolationProgram_correct_of_rows
    {n : ℕ} (matrix : Matrix (Fin n) (Fin n) ℚ)
    (coefficients : Fin n → ℚ)
    (firstExponents secondExponents :
      List ((List Unit × List Unit) × List Unit))
    (firstValues secondValues : List ((ℚ × ℚ) × ℚ))
    (hrows :
      xzzRationalKroneckerRowsProgram.run
          (xzzRationalMonomialMatrixProgram.run
            (firstExponents, firstValues),
           xzzRationalMonomialMatrixProgram.run
            (secondExponents, secondValues)) =
        List.ofFn fun i : Fin n => List.ofFn (matrix i))
    (hdet : matrix.det ≠ 0) :
    xzzRationalTwoGridInterpolationProgram.run
        (((firstExponents, firstValues),
          (secondExponents, secondValues)),
          List.ofFn (matrix *ᵥ coefficients)) =
      List.ofFn coefficients := by
  rw [xzzRationalTwoGridInterpolationProgram_run, hrows]
  exact xzzRationalSquareSolveProgram_correct
    matrix coefficients hdet

/-- The complete two-grid readout is exact whenever the two
individual rational endpoint matrices are nonsingular. The flattened
matrix shape and row order are proved by the paid printer theorem. -/
theorem xzzRationalTwoGridInterpolationProgram_correct
    {r s : ℕ}
    (firstExponents : Fin r →
      (List Unit × List Unit) × List Unit)
    (firstValues : Fin r → (ℚ × ℚ) × ℚ)
    (secondExponents : Fin s →
      (List Unit × List Unit) × List Unit)
    (secondValues : Fin s → (ℚ × ℚ) × ℚ)
    (coefficients : Fin (r * s) → ℚ)
    (hfirst :
      (xzzRationalEndpointMatrix
        firstExponents firstValues).det ≠ 0)
    (hsecond :
      (xzzRationalEndpointMatrix
        secondExponents secondValues).det ≠ 0) :
    let matrix := xzzRationalKroneckerFlatMatrix
      (xzzRationalEndpointMatrix
        firstExponents firstValues)
      (xzzRationalEndpointMatrix
        secondExponents secondValues)
    xzzRationalTwoGridInterpolationProgram.run
        (((List.ofFn firstExponents,
            List.ofFn firstValues),
          (List.ofFn secondExponents,
            List.ofFn secondValues)),
          List.ofFn (matrix *ᵥ coefficients)) =
      List.ofFn coefficients := by
  intro matrix
  apply xzzRationalTwoGridInterpolationProgram_correct_of_rows
    matrix coefficients
      (List.ofFn firstExponents)
      (List.ofFn secondExponents)
      (List.ofFn firstValues)
      (List.ofFn secondValues)
  · simpa only [xzzRationalMonomialMatrixProgram_finite] using
      xzzRationalKroneckerRowsProgram_finite
        (xzzRationalEndpointMatrix
          firstExponents firstValues)
        (xzzRationalEndpointMatrix
          secondExponents secondValues)
  · exact xzzRationalKroneckerFlatMatrix_det_ne_zero
      _ _ hfirst hsecond

end SymPlGH.Bridge
