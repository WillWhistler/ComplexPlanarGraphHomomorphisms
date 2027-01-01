module

public import SymPlGH.Core.GroupedReferenceCopyNaturality

/-!
# Specialness of the grouped reference product on its support

The two COPYs are followed by the actual mixed exchange at the
middle ports. Its unitary law and its simultaneous projection
slide keep the two copies of the regular support.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker Matrix

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "I[" T "]" => (1 : Matrix T T ℂ)

/-- Interleave the two pairs by their genuine mixed middle crossing. -/
abbrev groupInterchange (e : Matrix (B × A) (A × B) ℂ) :
    Matrix ((A × B) × (A × B)) ((A × A) × (B × B)) ℂ :=
  let middle := (I[A] ⊗ₖ e).submatrix (Equiv.prodAssoc A B A) (Equiv.prodAssoc A A B)
  (middle ⊗ₖ I[B]).submatrix (Equiv.prodAssoc (A × B) A B).symm (Equiv.prodAssoc (A × A) B B).symm

/-- Separate the two original COPYs from their output regrouping. -/
theorem groupedReferenceCopy_factor (f : Matrix (A × A) A ℂ) (g : Matrix (B × B) B ℂ)
    (e : Matrix (B × A) (A × B) ℂ) :
    groupedReferenceCopy f g e = groupInterchange e * (f ⊗ₖ g) := rfl

/-- Regrouping at the middle ports preserves the isometry
of the genuine mixed exchange. -/
theorem groupInterchange_isometry (e : Matrix (B × A) (A × B) ℂ)
    (iso : eᴴ * e = 1) : (groupInterchange e)ᴴ * groupInterchange e = 1 := by
  let mid := (I[A] ⊗ₖ e).submatrix (Equiv.prodAssoc A B A) (Equiv.prodAssoc A A B)
  have midIso : midᴴ * mid = 1 := by
    dsimp only [mid]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  change ((mid ⊗ₖ I[B]).submatrix _ _)ᴴ * (mid ⊗ₖ I[B]).submatrix _ _ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, midIso,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The mixed exchange's isometry makes the grouped pair of raw
COPYs an isometry in the actual boundary order. -/
theorem groupedReferenceCopy_isometry
    (f : Matrix (A × A) A ℂ) (g : Matrix (B × B) B ℂ) (e : Matrix (B × A) (A × B) ℂ)
    (isoF : fᴴ * f = 1) (isoG : gᴴ * g = 1) (isoE : eᴴ * e = 1) :
    (groupedReferenceCopy f g e)ᴴ * groupedReferenceCopy f g e = 1 := by
  rw [groupedReferenceCopy_factor, Matrix.conjTranspose_mul, Matrix.mul_assoc (f ⊗ₖ g)ᴴ,
    ← Matrix.mul_assoc (groupInterchange e)ᴴ, groupInterchange_isometry e isoE, Matrix.one_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, isoF, isoG, Matrix.one_kronecker_one]

end SymPlGH.CopyPartition
