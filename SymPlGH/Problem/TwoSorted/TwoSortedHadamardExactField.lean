module

public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedGradedConnector

/-!
# Hadamard orthogonality in an exact presented field

A complex Hadamard certificate for an embedded algebraic block gives the
inverse row and column identities in the exact field itself. These are the
identities used by the physical graded connectors and their exact-value
oracle reductions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- Embedded complex row orthogonality descends to the exact source field. -/
theorem exact_inverse_row_orthogonality_of_hadamard
    {C K : Type*} [Fintype C] [DecidableEq C] [Field K]
    (block : C → C → K) (embedding : K →+* ℂ)
    (hHadamard : Matrix.IsHadamard
      (fun i j : C => embedding (block i j)))
    (x y : C) :
    (∑ z : C, block x z * (block y z)⁻¹) =
      scaledEqualityConnector (Fintype.card C : K) x y := by
  apply embedding.injective
  calc
    embedding (∑ z : C, block x z * (block y z)⁻¹) =
        ∑ z : C, embedding (block x z) *
          (embedding (block y z))⁻¹ := by simp
    _ = scaledEqualityConnector (Fintype.card C : ℂ) x y :=
      hadamard_inverse_row_orthogonality
        (fun i j : C => embedding (block i j)) hHadamard x y
    _ = embedding (scaledEqualityConnector (Fintype.card C : K) x y) := by
      by_cases hxy : x = y <;> simp [scaledEqualityConnector, hxy]

/-- Embedded complex column orthogonality descends to the exact source field. -/
theorem exact_inverse_column_orthogonality_of_hadamard
    {C K : Type*} [Fintype C] [DecidableEq C] [Field K]
    (block : C → C → K) (embedding : K →+* ℂ)
    (hHadamard : Matrix.IsHadamard
      (fun i j : C => embedding (block i j)))
    (x y : C) :
    (∑ z : C, block z x * (block z y)⁻¹) =
      scaledEqualityConnector (Fintype.card C : K) x y := by
  apply embedding.injective
  calc
    embedding (∑ z : C, block z x * (block z y)⁻¹) =
        ∑ z : C, embedding (block z x) *
          (embedding (block z y))⁻¹ := by simp
    _ = scaledEqualityConnector (Fintype.card C : ℂ) x y :=
      hadamard_inverse_column_orthogonality
        (fun i j : C => embedding (block i j)) hHadamard x y
    _ = embedding (scaledEqualityConnector (Fintype.card C : K) x y) := by
      by_cases hxy : x = y <;> simp [scaledEqualityConnector, hxy]

end SymPlGH.TwoSorted
