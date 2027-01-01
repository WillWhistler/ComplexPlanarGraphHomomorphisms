module

public import SymPlGH.Core.XZZConcreteTransferPower
public import SymPlGH.Core.XZZDegreeThreeInterpolation

/-!
# Nonsingularity of the physical rational XZZ endpoint grid

The basis in this file uses an explicit cast between the homogeneous
submodule and its supported monoid-algebra presentation. This exposes
the monomial values needed to compare physical rows to the abstract
spectral interpolation matrix.
-/

@[expose] public section

namespace SymPlGH.XZZ

open Module
open scoped BigOperators Matrix

abbrev Poly3 := MvPolynomial (Fin 3) ℝ

private theorem submoduleCast_val {M : Type*}
    [AddCommMonoid M] [Module ℝ M]
    {S T : Submodule ℝ M} (h : S = T) (x : T) :
    ((LinearEquiv.cast (R := ℝ)
      (M := fun U : Submodule ℝ M => U) h).symm x).val =
      x.val := by
  cases h
  rfl

/-- Homogeneous polynomials of degree `n` in three variables are finitely supported functions on
    monomials. -/
noncomputable def xzzPhysicalHomogeneousEquiv (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n ≃ₗ[ℝ]
      DegreeThreeMonomial n →₀ ℝ :=
  (LinearEquiv.cast (R := ℝ)
    (M := fun U : Submodule ℝ Poly3 => U)
    (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
      (Fin 3) ℝ n)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp
      {d : Fin 3 →₀ ℕ | d.degree = n})

/-- The monomial basis of homogeneous polynomials of degree `n` in three variables. -/
noncomputable def xzzPhysicalHomogeneousBasis (n : ℕ) :
    Basis (DegreeThreeMonomial n) ℝ
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) :=
  (Finsupp.basisSingleOne :
    Basis (DegreeThreeMonomial n) ℝ
      (DegreeThreeMonomial n →₀ ℝ)).map
        (xzzPhysicalHomogeneousEquiv n).symm

private theorem xzzPhysicalHomogeneousBasis_val (n : ℕ)
    (d : DegreeThreeMonomial n) :
    (xzzPhysicalHomogeneousBasis n d).val =
      MvPolynomial.monomial d.val 1 := by
  apply MvPolynomial.ext
  intro exponent
  simp only [xzzPhysicalHomogeneousBasis, Module.Basis.map_apply,
    Finsupp.coe_basisSingleOne,
    xzzPhysicalHomogeneousEquiv, LinearEquiv.symm_trans_apply]
  rw [submoduleCast_val]
  simp [AddMonoidAlgebra.supportedEquivFinsupp]
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  simp [Finsupp.single_apply]

/-- Coefficients of the physical three-coordinate substitution in an
explicitly evaluated monomial basis. -/
noncomputable def xzzPhysicalCoefficientMatrix
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) :
    Matrix (DegreeThreeMonomial n) (DegreeThreeMonomial n) ℝ :=
  LinearMap.toMatrix (xzzPhysicalHomogeneousBasis n)
    (xzzPhysicalHomogeneousBasis n)
    (homogeneousCoordinateSubstitution A n)

/-- The physical coefficient matrix is invertible. -/
theorem xzzPhysicalCoefficientMatrix_det_ne_zero
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0)
    (n : ℕ) :
    (xzzPhysicalCoefficientMatrix A n).det ≠ 0 := by
  simpa only [xzzPhysicalCoefficientMatrix,
    LinearMap.det_toMatrix] using
      homogeneousCoordinateSubstitution_det_ne_zero A hA n

/-- Each physical coefficient column evaluates to its substituted
homogeneous monomial. This is the matrix identity needed to identify
the rational cap queries with spectral interpolation rows. -/
theorem xzzPhysicalCoefficientMatrix_eval
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ)
    (vector : Fin 3 → ℝ) (d : DegreeThreeMonomial n) :
    (∑ e : DegreeThreeMonomial n,
      xzzPhysicalCoefficientMatrix A n e d *
        ∏ i : Fin 3, vector i ^ e.val i) =
      ∏ i : Fin 3, (A.mulVec vector i) ^ d.val i := by
  let b := xzzPhysicalHomogeneousBasis n
  let p := homogeneousCoordinateSubstitution A n (b d)
  have hsum := b.sum_repr p
  have hbasis (e : DegreeThreeMonomial n) :
      (b e).val = MvPolynomial.monomial e.val 1 :=
    xzzPhysicalHomogeneousBasis_val n e
  have hleft :
      MvPolynomial.eval vector p.val =
        ∑ e : DegreeThreeMonomial n,
          xzzPhysicalCoefficientMatrix A n e d *
            ∏ i : Fin 3, vector i ^ e.val i := by
    calc
      MvPolynomial.eval vector p.val =
          MvPolynomial.eval vector
            (∑ e : DegreeThreeMonomial n,
              (b.repr p) e • (b e)).val := by rw [hsum]
      _ = ∑ e : DegreeThreeMonomial n,
            (b.repr p) e * ∏ i : Fin 3, vector i ^ e.val i := by
        simp only [Submodule.coe_sum, Submodule.coe_smul,
          MvPolynomial.eval_sum]
        simp_rw [hbasis]
        simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      _ = _ := by
        simp [xzzPhysicalCoefficientMatrix, b, p,
          LinearMap.toMatrix_apply]
  have hright :
      MvPolynomial.eval vector p.val =
        ∏ i : Fin 3, (A.mulVec vector i) ^ d.val i := by
    change MvPolynomial.eval vector
      (coordinateSubstitution A (b d).val) = _
    rw [eval_coordinateSubstitution]
    rw [xzzPhysicalHomogeneousBasis_val]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  exact hleft.symm.trans hright

/-- Moving from abstract times `0,1,…` to physical block lengths
`1,2,…` multiplies each spectral coordinate by its nonzero eigenvalue. -/
noncomputable def xzzPhysicalShiftedCoordinates :
    Matrix (Fin 3) (Fin 3) ℝ :=
  xzzEigenCoordinateMatrix * Matrix.diagonal xzzEigen

/-- The eigenvalues are nonzero. -/
theorem xzzEigen_ne_zero (i : Fin 3) : xzzEigen i ≠ 0 := by
  fin_cases i <;>
    simp [xzzEigen, ne_of_gt xzzAlpha_pos,
      ne_of_gt xzzBeta_pos, ne_of_gt xzzGamma_pos]

/-- The shifted coordinate matrix is invertible. -/
theorem xzzPhysicalShiftedCoordinates_det_ne_zero :
    xzzPhysicalShiftedCoordinates.det ≠ 0 := by
  rw [xzzPhysicalShiftedCoordinates, Matrix.det_mul,
    Matrix.det_diagonal]
  exact mul_ne_zero xzzEigenCoordinateMatrix_det_ne_zero
    (Finset.prod_ne_zero_iff.mpr
      (fun i _ => xzzEigen_ne_zero i))

/-- The shifted coordinates applied to the eigenvalue powers give the spectral cap. -/
theorem xzzPhysicalShiftedCoordinates_mulVec (time : ℕ) :
    xzzPhysicalShiftedCoordinates.mulVec
        (fun i => xzzEigen i ^ time) =
      xzzSpectralCap (time + 1) := by
  have hdiag :
      (Matrix.diagonal xzzEigen).mulVec
          (fun i => xzzEigen i ^ time) =
        (fun i => xzzEigen i * xzzEigen i ^ time) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  rw [xzzPhysicalShiftedCoordinates,
    ← Matrix.mulVec_mulVec, hdiag]
  change xzzEigenCoordinateMatrix.mulVec
      (fun i => xzzEigen i * xzzEigen i ^ time) = _
  simp only [xzzSpectralCap, pow_succ']

/-- The product of eigenvalue powers is the monomial node. -/
theorem xzzEigen_product_eq_monomialNode (n : ℕ)
    (d : DegreeThreeMonomial n) :
    (∏ i : Fin 3, xzzEigen i ^ d.val i) =
      degreeThreeMonomialNode n
        xzzAlpha xzzBeta xzzGamma d := by
  simp [degreeThreeMonomialNode, xzzEigen,
    Fin.prod_univ_succ]
  ac_rfl

/-- The matrix of the linear change of variables `A` on degree-`n` homogeneous polynomials, in
    numbered monomial coordinates. -/
noncomputable def xzzPhysicalCoefficientNumbered
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) :
    Matrix (Fin (Fintype.card (DegreeThreeMonomial n)))
      (Fin (Fintype.card (DegreeThreeMonomial n))) ℝ :=
  (xzzPhysicalCoefficientMatrix A n).reindex
    (Fintype.equivFin (DegreeThreeMonomial n))
    (Fintype.equivFin (DegreeThreeMonomial n))

/-- The numbered coefficient matrix is invertible. -/
theorem xzzPhysicalCoefficientNumbered_det_ne_zero
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0)
    (n : ℕ) :
    (xzzPhysicalCoefficientNumbered A n).det ≠ 0 := by
  simpa only [xzzPhysicalCoefficientNumbered,
    Matrix.det_reindex_self] using
      xzzPhysicalCoefficientMatrix_det_ne_zero A hA n

/-- Rows `1,2,…` are the actual available capped-block lengths. Each
column is a homogeneous degree-`n` monomial in the three physical cap
values. -/
noncomputable def xzzPhysicalEndpointRealMatrix (n : ℕ) :
    Matrix (Fin (Fintype.card (DegreeThreeMonomial n)))
      (Fin (Fintype.card (DegreeThreeMonomial n))) ℝ :=
  fun row column =>
    ∏ i : Fin 3,
      xzzCappedTransferReal (row.val + 1) i ^
        ((Fintype.equivFin (DegreeThreeMonomial n)).symm column).val i

private theorem xzzPhysicalEndpointRealMatrix_eq_interpolation
    (n : ℕ) :
    xzzPhysicalEndpointRealMatrix n =
      interpolationMatrix
        (numberedDegreeThreeMonomialNode n
          xzzAlpha xzzBeta xzzGamma)
        (xzzPhysicalCoefficientNumbered
          xzzPhysicalShiftedCoordinates n) := by
  ext row column
  let d := (Fintype.equivFin (DegreeThreeMonomial n)).symm column
  let eigenPower : Fin 3 → ℝ := fun i => xzzEigen i ^ row.val
  have hrow :
      xzzCappedTransferReal (row.val + 1) =
        xzzPhysicalShiftedCoordinates.mulVec eigenPower := by
    rw [xzzCappedTransferReal_eq_spectral]
    exact (xzzPhysicalShiftedCoordinates_mulVec row.val).symm
  have hnode (e : DegreeThreeMonomial n) :
      (∏ i : Fin 3, eigenPower i ^ e.val i) =
        (degreeThreeMonomialNode n
          xzzAlpha xzzBeta xzzGamma e) ^ row.val := by
    calc
      (∏ i : Fin 3, eigenPower i ^ e.val i) =
          ∏ i : Fin 3, (xzzEigen i ^ e.val i) ^ row.val := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [eigenPower, ← pow_mul]
        rw [Nat.mul_comm]
      _ = (∏ i : Fin 3, xzzEigen i ^ e.val i) ^ row.val := by
        rw [Finset.prod_pow]
      _ = _ := by rw [xzzEigen_product_eq_monomialNode]
  have heval := xzzPhysicalCoefficientMatrix_eval
    xzzPhysicalShiftedCoordinates n eigenPower d
  calc
    xzzPhysicalEndpointRealMatrix n row column =
        ∏ i : Fin 3,
          (xzzPhysicalShiftedCoordinates.mulVec eigenPower i) ^
            d.val i := by
      simp only [xzzPhysicalEndpointRealMatrix, d, ← hrow]
    _ = ∑ e : DegreeThreeMonomial n,
          xzzPhysicalCoefficientMatrix
            xzzPhysicalShiftedCoordinates n e d *
            ∏ i : Fin 3, eigenPower i ^ e.val i := heval.symm
    _ = ∑ index : Fin (Fintype.card (DegreeThreeMonomial n)),
          (numberedDegreeThreeMonomialNode n
            xzzAlpha xzzBeta xzzGamma index) ^ row.val *
            xzzPhysicalCoefficientNumbered
              xzzPhysicalShiftedCoordinates n index column := by
      apply Fintype.sum_equiv
        (Fintype.equivFin (DegreeThreeMonomial n))
      intro e
      simp [xzzPhysicalCoefficientNumbered,
        Matrix.reindex_apply, hnode e,
        numberedDegreeThreeMonomialNode, d, mul_comm]
    _ = interpolationMatrix
          (numberedDegreeThreeMonomialNode n
            xzzAlpha xzzBeta xzzGamma)
          (xzzPhysicalCoefficientNumbered
            xzzPhysicalShiftedCoordinates n) row column := by
      exact (interpolationMatrix_apply _ _ row column).symm

/-- The real endpoint matrix is invertible. -/
theorem xzzPhysicalEndpointRealMatrix_det_ne_zero (n : ℕ) :
    (xzzPhysicalEndpointRealMatrix n).det ≠ 0 := by
  rw [xzzPhysicalEndpointRealMatrix_eq_interpolation]
  exact interpolationMatrix_det_ne_zero _ _
    (numberedDegreeThreeMonomialNode_injective_of_no_relation
      n xzzAlpha xzzBeta xzzGamma
      (ne_of_gt xzzAlpha_pos) (ne_of_gt xzzBeta_pos)
      (ne_of_gt xzzGamma_pos)
      xzzSpectrum_no_homogeneous_relation)
    (xzzPhysicalCoefficientNumbered_det_ne_zero
      xzzPhysicalShiftedCoordinates
      xzzPhysicalShiftedCoordinates_det_ne_zero n)

/-- The actual machine-readable endpoint grid has rational entries:
the `row`th block uses physical length `row + 1`. -/
noncomputable def xzzPhysicalEndpointRatMatrix (n : ℕ) :
    Matrix (Fin (Fintype.card (DegreeThreeMonomial n)))
      (Fin (Fintype.card (DegreeThreeMonomial n))) ℚ :=
  fun row column =>
    ∏ i : Fin 3,
      xzzCappedTransfer (row.val + 1) i ^
        ((Fintype.equivFin (DegreeThreeMonomial n)).symm column).val i

/-- The rational endpoint matrix maps to the real one. -/
theorem xzzPhysicalEndpointRatMatrix_toReal (n : ℕ) :
    (xzzPhysicalEndpointRatMatrix n).map (Rat.castHom ℝ) =
      xzzPhysicalEndpointRealMatrix n := by
  ext row column
  simp [xzzPhysicalEndpointRatMatrix,
    xzzPhysicalEndpointRealMatrix,
    xzzCappedTransferReal]

/-- The rational endpoint matrix used for the actual lengths
`1,2,…` is nonsingular at every homogeneous degree. -/
theorem xzzPhysicalEndpointRatMatrix_det_ne_zero (n : ℕ) :
    (xzzPhysicalEndpointRatMatrix n).det ≠ 0 := by
  have hcastdet :
      ((xzzPhysicalEndpointRatMatrix n).det : ℝ) =
        (xzzPhysicalEndpointRealMatrix n).det := by
    rw [← xzzPhysicalEndpointRatMatrix_toReal n]
    exact (Rat.castHom ℝ).map_det _
  intro hzero
  apply xzzPhysicalEndpointRealMatrix_det_ne_zero n
  rw [← hcastdet, hzero]
  norm_num

end SymPlGH.XZZ
