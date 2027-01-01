module

public import SymPlGH.Core.BoundedMatrixWordFeatureSamples

/-!
# Supplied explicit action tables for bounded matrix features

The bounded monomial feature vector can be computed directly as a
finite product of coordinate powers. A supplied finite matrix for
each generator acts on these vectors by ordinary matrix-vector
multiplication. Its stated correctness law identifies the action
with left multiplication of the original matrices. This avoids the
noncomputable `MvPolynomial.coeff` definition in the basis search;
constructing and encoding valid tables with polynomial bit cost is
a separate obligation.
-/

@[expose] public section

namespace SymPlGH

variable {F X A : Type}
  [Field F] [Fintype X] [DecidableEq X]

/-- Direct finite-product evaluation of a bounded monomial feature.
Unlike the polynomial representation, this is a field-level function
when the supplied coordinate values and field operations compute. -/
def directBoundedMonomialFeatureVector (n : ℕ)
    (coordinates : X × X → F) :
    BoundedMonomialExponent (X × X) n → F :=
  fun e => ∏ ij : X × X,
    coordinates ij ^ (e.1 ij).val

/-- The directly computed bounded monomial feature vector equals the bounded monomial feature
    vector. -/
theorem directBoundedMonomialFeatureVector_eq
    (n : ℕ) (coordinates : X × X → F) :
    directBoundedMonomialFeatureVector (F := F) n
        coordinates =
      boundedMonomialFeatureVector (X × X) F n
        coordinates := by
  funext e
  exact (boundedMonomialFeatureVector_apply
    (X × X) F n e coordinates).symm

/-- Exact supplied generator-action matrices for the bounded
monomial feature representation. The correctness law is a resource
hypothesis; arbitrary input tables are not silently certified. -/
structure SuppliedBoundedMatrixActionTable
    (n : ℕ) (generators : A → Matrix X X F) where
  entries : A → Matrix
    (BoundedMonomialExponent (X × X) n)
    (BoundedMonomialExponent (X × X) n) F
  correct : ∀ (a : A) (M : Matrix X X F),
    Matrix.mulVec (entries a)
        (directBoundedMonomialFeatureVector (F := F) n
          (matrixCoordinates M)) =
      directBoundedMonomialFeatureVector (F := F) n
        (matrixCoordinates (generators a * M))

/-- The explicit finite-table linear action used by the executable
positive-word feature search. -/
def SuppliedBoundedMatrixActionTable.action
    {n : ℕ} {generators : A → Matrix X X F}
    (table : SuppliedBoundedMatrixActionTable n generators)
    (a : A) :
    (BoundedMonomialExponent (X × X) n → F) →ₗ[F]
      (BoundedMonomialExponent (X × X) n → F) :=
  Matrix.mulVecLin (table.entries a)

/-- Every positive word of supplied generators evaluates to the
direct bounded monomial feature vector of its matrix product. -/
theorem SuppliedBoundedMatrixActionTable.positiveWordVector_eq
    {n : ℕ} {generators : A → Matrix X X F}
    (table : SuppliedBoundedMatrixActionTable n generators)
    (word : List A) :
    positiveWordVector
        (directBoundedMonomialFeatureVector (F := F) n
          (matrixCoordinates (1 : Matrix X X F)))
        table.action word =
      directBoundedMonomialFeatureVector (F := F) n
        (matrixCoordinates
          (positiveMatrixWord generators word)) := by
  induction word with
  | nil => rfl
  | cons a word ih =>
      change table.action a
          (positiveWordVector
            (directBoundedMonomialFeatureVector (F := F) n
              (matrixCoordinates (1 : Matrix X X F)))
            table.action word) =
        directBoundedMonomialFeatureVector (F := F) n
          (matrixCoordinates
            (generators a * positiveMatrixWord generators word))
      rw [ih]
      exact table.correct a (positiveMatrixWord generators word)

end SymPlGH
