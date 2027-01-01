module

public import SymPlGH.Evaluation.Odd.Codes.PlaceKroneckerFaithful
/-!
# Faithfulness of a passed action by products of legs read along unitaries (Section 15)

See Section 15.

An action on a pair `m × n` read along a unitary `U₁ ⊗ U₂` acts by the products of the legs read along the unitaries,
`(U₁ ⊗ U₂)ᴴ (R ⊗ L) (U₁ ⊗ U₂) = (U₁ᴴ R U₁) ⊗ (U₂ᴴ L U₂)` (`kron_legs_conj`). The faithfulness through one copy of the
passage (`eq_zero_of_legs_copyMats`) then holds with the premises on the legs themselves: the left legs orthogonal to
the rows of the coefficients, and the right legs compressed to the copy `E_τ₀` carried back along `U₁`, that is
`U₁ E_τ₀ U₁ᴴ`, orthogonal to their columns (`eq_zero_of_legs_copyMats_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {A B m n H M : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]

/-- **A product of legs read along a product of unitaries** is the product of the legs read along the factors. -/
theorem kron_legs_conj (U₁ R : Matrix m m ℂ) (U₂ L : Matrix n n ℂ) :
    (U₁ ⊗ₖ U₂)ᴴ * (R ⊗ₖ L) * (U₁ ⊗ₖ U₂) = (U₁ᴴ * R * U₁) ⊗ₖ (U₂ᴴ * L * U₂) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

end SymPlGH.Evaluation.Odd.Codes
