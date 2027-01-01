module

public import SymPlGH.Core.NormalizedKrausChannel
public import SymPlGH.Core.OnePortGramProjection

/-!
# The quarter-turned Choi coefficients

The ordered cyclic cut of a Gram channel reads the transposed
Gram with the two tensor factors exchanged. It is again a positive
Gram, now on the two coordinates of each Kraus matrix.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical ComplexOrder

variable {I Z : Type*} [Fintype I] [Fintype Z]

omit [Fintype I] in
/-- Apply the channel reshuffle to a Gram coefficient matrix.
The rotated Kraus factor swaps its two sites and conjugates. -/
theorem adjacentChoiOperator_normalizedGramChannel
    (U : Matrix (I × I) Z ℂ) (mass : ℕ) :
    adjacentChoiOperator (normalizedGramChannel U mass) =
      (mass : ℂ)⁻¹ • (adjointAdjacentFactor U * (adjointAdjacentFactor U)ᴴ) := by
  ext p q
  simp only [adjacentChoiOperator,normalizedGramChannel,Matrix.of_apply,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,adjointAdjacentFactor,starRingEnd_apply,
    star_star,mul_comm]

/-- The Choi operator of a normalized Gram channel is positive semidefinite. -/
theorem adjacentChoiOperator_normalizedGramChannel_posSemidef
    (U : Matrix (I × I) Z ℂ) (mass : ℕ) :
    (adjacentChoiOperator (normalizedGramChannel U mass)).PosSemidef := by
  rw [adjacentChoiOperator_normalizedGramChannel]
  have scalar : (0 : ℂ) ≤ (mass : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul scalar

omit [Fintype I] [Fintype Z] in
/-- The four-index reshuffle loses no coefficients. -/
theorem adjacentChoiOperator_injective :
    Function.Injective (adjacentChoiOperator : Matrix (I × I) (I × I) ℂ → _) := by
  intro A B same
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrArg (fun M => M (j,l) (i,k)) same

end SymPlGH
