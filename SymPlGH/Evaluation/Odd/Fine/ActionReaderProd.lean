module

public import Mathlib

/-!
# Products of action readers as one sum over tuples of coordinates (Lemma 15.17)

Lemma 15.17 (a piece is read on a tuple of slots, its reader the product of the readers of
its legs).

A product of two sums of Kronecker products is the sum over pairs of the products of the factors
(`sum_kron_mul_sum_kron`). For the refined piece `D^L D^R D^Z Θ` with the centre cut `D^Z` commuting with the reader
`Θ`, the product is the sum over the tuples `(((h_L, h_R), h), z)` of
`(r_L r_R r_J r_Z) ⊗ ((α_(h_L) β_(h_R) ρ_h) ρ^Z_z)` (`refinedPiece_expand`): slices with the centre slice last, as
`RecordDatum.wordMatChart_piece_placeCut_rows_centre` reads them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {G W : Type} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]

/-- **A product of two sums of Kronecker products** is the sum over pairs of the products of the factors. -/
theorem sum_kron_mul_sum_kron {X₁ X₂ : Type} [Fintype X₁] [Fintype X₂] (a : X₁ → Matrix G G ℂ)
    (α : X₁ → Matrix W W ℂ) (b : X₂ → Matrix G G ℂ) (β : X₂ → Matrix W W ℂ) :
    (∑ x, a x ⊗ₖ α x) * (∑ y, b y ⊗ₖ β y) = ∑ z : X₁ × X₂, (a z.1 * b z.2) ⊗ₖ (α z.1 * β z.2) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (Matrix.mul_kronecker_mul _ _ _ _).symm

end SymPlGH.Evaluation.Odd.Fine
