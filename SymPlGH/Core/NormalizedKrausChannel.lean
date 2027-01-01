module

public import SymPlGH.Core.ChoiMarginalAnchors
public import SymPlGH.Core.ChannelAnchoredOperator

/-!
# Anchors of a normalized Kraus channel

The two covariances determine the two identities. A common
eigenline of the Kraus matrices and their adjoints gives a second
anchor, with normalization determined by its summed eigenvalue
norms.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I Z : Type*} [Fintype I] [Fintype Z]

/-- Normalize the coefficient matrix of the Gram Choi map by its
positive common mass. -/
noncomputable def normalizedGramChannel (U : Matrix (I × I) Z ℂ) (mass : ℕ) :
    Matrix (I × I) (I × I) ℂ :=
  (mass : ℂ)⁻¹ • adjacentChoiOperator (U * Uᴴ)

/-- The normalized Gram channel acts on the entries of `A` as the averaged sum of conjugations by
    its Kraus operators. -/
theorem normalizedGramChannel_kraus (U : Matrix (I × I) Z ℂ) (mass : ℕ)
    (A : Matrix I I ℂ) :
    normalizedGramChannel U mass *ᵥ entries A =
      entries ((mass : ℂ)⁻¹ • ∑ z, adjacentKraus U z * (A * (adjacentKraus U z)ᴴ)) := by
  unfold normalizedGramChannel
  rw [Matrix.smul_mulVec, ← applyAdjacentChoi_gram_eq_kraus_sum]
  rfl

omit [Fintype I] in
/-- The adjoint of a normalized Gram channel is the normalized Gram channel of the adjoint factor. -/
theorem normalizedGramChannel_adjoint (U : Matrix (I × I) Z ℂ) (mass : ℕ) :
    (normalizedGramChannel U mass)ᴴ = normalizedGramChannel (adjointAdjacentFactor U) mass := by
  unfold normalizedGramChannel
  rw [Matrix.conjTranspose_smul, star_inv₀, star_natCast, adjacentChoiOperator_gram_adjoint]

omit [Fintype I] [Fintype Z] in
/-- The Kraus operators of the adjoint factor are the adjoints of the Kraus operators. -/
theorem adjacentKraus_adjointAdjacentFactor (U : Matrix (I × I) Z ℂ) (z : Z) :
    adjacentKraus (adjointAdjacentFactor U) z = (adjacentKraus U z)ᴴ := rfl

/-- The common covariance gives unitality of the normalized map. -/
theorem normalizedGramChannel_identity [DecidableEq I] (U : Matrix (I × I) Z ℂ) {mass : ℕ}
    (positive : 0 < mass)
    (covariance : (∑ z, adjacentKraus U z * (adjacentKraus U z)ᴴ) =
      (mass : ℂ) • (1 : Matrix I I ℂ)) :
    normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) =
      entries (1 : Matrix I I ℂ) := by
  rw [normalizedGramChannel_kraus]
  simp only [Matrix.one_mul, covariance, smul_smul, inv_mul_cancel₀ (show (mass : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr positive.ne'),
    one_smul]

/-- The opposite covariance is trace preservation, read as the
adjoint fixing the identity coefficients. -/
theorem normalizedGramChannel_adjoint_identity [DecidableEq I] (U : Matrix (I × I) Z ℂ) {mass : ℕ}
    (positive : 0 < mass)
    (covariance : (∑ z, (adjacentKraus U z)ᴴ * adjacentKraus U z) =
      (mass : ℂ) • (1 : Matrix I I ℂ)) :
    (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) =
      entries (1 : Matrix I I ℂ) := by
  rw [normalizedGramChannel_adjoint]
  apply normalizedGramChannel_identity _ positive
  simpa only [adjacentKraus_adjointAdjacentFactor,Matrix.conjTranspose_conjTranspose] using covariance

/-- A family of Kraus matrices preserving one line fixes its
Gram vector when the sum of squared multipliers is the mass. -/
theorem normalizedGramChannel_eigenline (U : Matrix (I × I) Z ℂ) {mass : ℕ}
    (positive : 0 < mass) (eta : I → ℂ) (values : Z → ℂ)
    (rows : ∀ z, adjacentKraus U z *ᵥ eta = values z • eta)
    (norm : (∑ z, values z * star (values z)) = (mass : ℂ)) :
    normalizedGramChannel U mass *ᵥ entries (Matrix.vecMulVec eta (star eta)) =
      entries (Matrix.vecMulVec eta (star eta)) := by
  rw [normalizedGramChannel_kraus]
  have line (z : Z) :
      adjacentKraus U z * (Matrix.vecMulVec eta (star eta) * (adjacentKraus U z)ᴴ) =
        (values z * star (values z)) • Matrix.vecMulVec eta (star eta) := by
    rw [Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.vecMul_conjTranspose, star_star,
      rows, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
  simp only [line, ← Finset.sum_smul, norm, smul_smul,
    inv_mul_cancel₀ (show (mass : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr positive.ne'), one_smul]

end SymPlGH
