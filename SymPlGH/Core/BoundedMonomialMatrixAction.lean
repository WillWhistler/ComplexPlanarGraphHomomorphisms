module

public import SymPlGH.Core.BoundedMonomialLinearAction
public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Left matrix multiplication acts on bounded monomial features

For a fixed matrix generator `G`, each coordinate of `G * M` is a
degree-one polynomial in the entries of `M`. Hence multiplication by
`G` acts linearly on the bounded monomial feature vector. This is the
algebraic generator action in the effective feature-basis algorithm.
-/

@[expose] public section

namespace SymPlGH

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F]

/-- A coordinate of left multiplication by `G`, as a polynomial in
the coordinates of the right factor. -/
noncomputable def matrixLeftEntryPolynomial
    (G : Matrix X X F) (ij : X × X) :
    MvPolynomial (X × X) F :=
  ∑ k : X, MvPolynomial.C (G ij.1 k) * MvPolynomial.X (k, ij.2)

/-- Each entry of left multiplication by a fixed matrix is a polynomial of total degree at most one
    in the coordinates. -/
theorem matrixLeftEntryPolynomial_totalDegree_le_one
    (G : Matrix X X F) (ij : X × X) :
    (matrixLeftEntryPolynomial G ij).totalDegree ≤ 1 := by
  classical
  unfold matrixLeftEntryPolynomial
  apply le_trans (MvPolynomial.totalDegree_finsetSum
    (Finset.univ : Finset X)
    (fun k => MvPolynomial.C (G ij.1 k) *
      MvPolynomial.X (k, ij.2)))
  apply Finset.sup_le
  intro k _
  rw [MvPolynomial.C_mul']
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    (by simp)

/-- The left entry polynomial evaluates to the entry of `G * M`. -/
theorem matrixLeftEntryPolynomial_eval
    (G M : Matrix X X F) (ij : X × X) :
    MvPolynomial.eval (matrixCoordinates M)
      (matrixLeftEntryPolynomial G ij) =
        (G * M) ij.1 ij.2 := by
  classical
  simp [matrixLeftEntryPolynomial, matrixCoordinates,
    Matrix.mul_apply, mul_comm]

/-- The exact finite-dimensional action of left multiplication by a
fixed matrix on total-degree at most `n` features. -/
noncomputable def boundedMonomialMatrixLeftAction (n : ℕ)
    (G : Matrix X X F) :
    (BoundedMonomialExponent (X × X) n → F) →ₗ[F]
      (BoundedMonomialExponent (X × X) n → F) :=
  boundedMonomialSubstitutionAction (X × X) F n
    (matrixLeftEntryPolynomial G)
    (matrixLeftEntryPolynomial_totalDegree_le_one G)

/-- The generator action reproduces the feature vector of the
positive product `G * M`. -/
theorem boundedMonomialMatrixLeftAction_apply_feature (n : ℕ)
    (G M : Matrix X X F) :
    boundedMonomialMatrixLeftAction n G
        (boundedMonomialFeatureVector (X × X) F n
          (matrixCoordinates M)) =
      boundedMonomialFeatureVector (X × X) F n
        (matrixCoordinates (G * M)) := by
  rw [boundedMonomialMatrixLeftAction,
    boundedMonomialSubstitutionAction_apply_feature]
  congr 1
  funext ij
  exact matrixLeftEntryPolynomial_eval G M ij

end SymPlGH
