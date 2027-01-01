module

public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The two placements of a successive passage

The block-product description of a passage through two cables
agrees with applying each passage to its adjacent factors.
Taking adjoints reverses these two placements.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {U V Y : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Y]

/-- The carrier passes the second cable and then the first. -/
theorem successiveCablePassage_eq_placements
    (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × V) (V × Y) ℂ) :
    successiveCablePassage left right =
      ((left ⊗ₖ (1 : Matrix V V ℂ)).submatrix (Equiv.prodAssoc Y U V).symm
        (Equiv.prodAssoc U Y V).symm) *
      (((1 : Matrix U U ℂ) ⊗ₖ right).submatrix id (Equiv.prodAssoc U V Y)) := by
  ext row col
  obtain ⟨y, u, v⟩ := row
  obtain ⟨⟨a, b⟩, z⟩ := col
  change (passageBlock left u a * passageBlock right v b) y z =
    ∑ t : U × (Y × V), (left (y, u) (t.1, t.2.1) * (1 : Matrix V V ℂ) v t.2.2) *
      ((1 : Matrix U U ℂ) t.1 a * right t.2 (b, z))
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [passageBlock, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp [mul_ite, ite_mul]
  · intro t _ off
    simp [off]
  · simp

/-- An adjoint successive passage undoes the adjacent crossings
in the reverse order. -/
theorem successiveCablePassage_adjoint_eq_placements
    (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × V) (V × Y) ℂ) :
    (successiveCablePassage left right)ᴴ =
      (((1 : Matrix U U ℂ) ⊗ₖ rightᴴ).submatrix (Equiv.prodAssoc U V Y) id) *
      ((leftᴴ ⊗ₖ (1 : Matrix V V ℂ)).submatrix (Equiv.prodAssoc U Y V).symm
        (Equiv.prodAssoc Y U V).symm) := by
  rw [successiveCablePassage_eq_placements]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

end SymPlGH.CopyPartition
