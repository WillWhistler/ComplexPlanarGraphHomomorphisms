module

public import SymPlGH.Bridge.Rational.RationalGaussianIndependentColumnWitnessProgram
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedCertificate
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedCoefficientMinor
public import SymPlGH.Bridge.Rational.RationalTwoPassInverseBothSweepsFinite
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Core.Rational.RationalIndependentSystemUnique
public import SymPlGH.Core.Rational.RationalSquareDetRank

/-!
# Exact Gaussian readout under independent columns

The source-paid Gaussian program, two-pass rational inverse, and
matrix-vector program produce the unique solution of a feasible
finite rational equality system whose columns are independent.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

private theorem augmentedLeading_squareWord
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : n ≤ m) :
    ((List.ofFn fun row : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b row)).take n).map
        (fun row => row.take n) =
      List.ofFn fun row : Fin n =>
        List.ofFn ((A.submatrix (Fin.castLE hn) id) row) := by
  rw [← Fin.ofFn_take_eq_take_ofFn hn, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  change (List.ofFn
      (rationalAugmentedMatrix A b (Fin.castLE hn row))).take n =
    List.ofFn (A (Fin.castLE hn row))
  rw [List.ofFn_succ']
  simp [rationalAugmentedMatrix_castSucc,
    List.concat_eq_append]

private theorem augmentedLeading_rhsWord
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : n ≤ m) :
    ((List.ofFn fun row : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b row)).take n).map
        (fun row => row[n]?.getD 0) =
      List.ofFn fun row : Fin n => b (Fin.castLE hn row) := by
  rw [← Fin.ofFn_take_eq_take_ofFn hn, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  change (List.ofFn
      (rationalAugmentedMatrix A b (Fin.castLE hn row)))[n]?.getD 0 =
    b (Fin.castLE hn row)
  simp only [List.getElem?_ofFn]
  rw [dite_eq_left (by omega : n < n + 1)]
  simpa only [Option.getD_some, Fin.last] using
    (rationalAugmentedMatrix_last A b (Fin.castLE hn row))

/-- An aligned full-column-rank Gaussian output has an invertible
leading square coefficient block. -/
theorem rationalGaussianLeadingSquare_det_ne_zero
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (hn : n ≤ m)
    (hzero : ∀ row : Fin m, n ≤ row.val →
      ∀ column : Fin n, A row column = 0)
    (hrank : A.rank = n) :
    (A.submatrix (Fin.castLE hn) id).det ≠ 0 := by
  apply (rationalSquare_rank_eq_iff_det_ne_zero _).mp
  exact (rationalLeadingRows_rank_eq_of_zero_tail A hn hzero).trans
    hrank

/-- On a feasible independent-column source, the physical witness
printer returns the unique rational solution as a canonical list. -/
theorem rationalGaussianIndependentColumnWitnessProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hcolumns : LinearIndependent ℚ A.col)
    (x : Fin n → ℚ) (hx : A *ᵥ x = b) :
    rationalGaussianIndependentColumnWitnessProgram.run
        ((List.ofFn fun row : Fin m => List.ofFn (A row),
          List.ofFn b), List.replicate n ()) =
      List.ofFn x := by
  obtain ⟨rank, result, hfold, hrank, hzero,
      hmatrixRank, hsolutions, _, _⟩ :=
    rationalHistoryGaussianOrderedSource_certificate A b
  have hAn : A.rank = n :=
    rationalIndependentColumns_rank A hcolumns
  have hrankn : rank = n := by
    have hsourceRank :=
      rationalHistoryGaussianOrderedSource_pivotCount_eq_rank A b
    rw [hfold] at hsourceRank
    exact hsourceRank.trans hAn
  have hn : n ≤ m := by
    rw [← hAn]
    exact A.rank_le_height
  have hresultRank : result.matrix.rank = n :=
    hmatrixRank.trans hAn
  have hzero' : ∀ row : Fin m, n ≤ row.val →
      ∀ column : Fin n, result.matrix row column = 0 := by
    simpa only [hrankn] using hzero
  let M : Matrix (Fin n) (Fin n) ℚ :=
    result.matrix.submatrix (Fin.castLE hn) id
  let c : Fin n → ℚ := fun row =>
    result.rhs (Fin.castLE hn row)
  have hdet : M.det ≠ 0 :=
    rationalGaussianLeadingSquare_det_ne_zero
      result.matrix hn hzero' hresultRank
  have hxresult : RationalSystem result.matrix result.rhs x :=
    (hsolutions x).mpr (by
      intro row
      change (A *ᵥ x) row = b row
      exact congrFun hx row)
  have hMx : M *ᵥ x = c := by
    funext row
    exact hxresult (Fin.castLE hn row)
  let : Invertible M :=
    ((Matrix.isUnit_iff_isUnit_det M).mpr
      (isUnit_iff_ne_zero.mpr hdet)).invertible
  have hinv : M⁻¹ *ᵥ c = x :=
    Matrix.inv_mulVec_eq_vec hMx.symm
  rw [rationalGaussianIndependentColumnWitnessProgram_run,
    rationalGaussianPhysicalSystemSource_typed,
    hfold, List.length_replicate]
  rw [augmentedLeading_squareWord result.matrix result.rhs hn,
    augmentedLeading_rhsWord result.matrix result.rhs hn]
  rw [rationalTwoPassInverseProgram_inverse_finite M hdet]
  rw [rationalMatrixVectorProgram_finite]
  exact congrArg List.ofFn hinv

end SymPlGH.Bridge
