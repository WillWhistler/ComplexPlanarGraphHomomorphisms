module

public import SymPlGH.Core.KrausChannelIntertwining
public import SymPlGH.Core.RotatedGramChannel

/-!
# Changing the finite indices of a Kraus factor

Both matrix-entry sites follow the same equivalence. This
preserves the coefficient cut and the Choi column Gram.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {H I Z : Type*} [Fintype H] [Fintype I] [Fintype Z]

omit [Fintype H] [Fintype I] [Fintype Z] in
/-- Reorder the two physical matrix-entry coordinates together. -/
def reindexedKrausFactor (e : H ≃ I) (U : Matrix (I×I) Z ℂ) : Matrix (H×H) Z ℂ :=
  U.submatrix (e.prodCongr e) id

omit [Fintype H] [Fintype I] in
/-- Reindexing the Kraus factor reindexes the normalised Gram channel. -/
theorem normalizedGramChannel_reindexedKrausFactor (e : H ≃ I) (U : Matrix (I×I) Z ℂ) (m : ℕ) :
    normalizedGramChannel (reindexedKrausFactor e U) m =
      (normalizedGramChannel U m).submatrix (e.prodCongr e) (e.prodCongr e) := rfl

/-- The channel of the reindexed Kraus factor reindexes its input along `e⁻¹`, applies the original
    channel and reindexes the output along `e`. -/
theorem apply_reindexedKrausFactor (e : H ≃ I) (U : Matrix (I×I) Z ℂ) (m : ℕ) (X : Matrix H H ℂ) :
    applyNormalizedGramChannel (reindexedKrausFactor e U) m X =
      (applyNormalizedGramChannel U m (X.submatrix e.symm e.symm)).submatrix e e := by
  ext i j
  change (normalizedGramChannel (reindexedKrausFactor e U) m *ᵥ entries X) (i,j) = _
  rw [normalizedGramChannel_reindexedKrausFactor,Matrix.submatrix_mulVec_equiv _ _ _ (e.prodCongr e)]
  rfl

omit [Fintype Z] in
/-- The rotated column Gram matrix of a reindexed Kraus factor equals that of the original factor. -/
theorem reindexedKrausFactor_rotated_columnGram (e : H ≃ I) (U : Matrix (I×I) Z ℂ) :
    (adjointAdjacentFactor (reindexedKrausFactor e U))ᴴ *
      adjointAdjacentFactor (reindexedKrausFactor e U) = (adjointAdjacentFactor U)ᴴ * adjointAdjacentFactor U := by
  change ((adjointAdjacentFactor U).submatrix (e.prodCongr e) id)ᴴ *
    ((adjointAdjacentFactor U).submatrix (e.prodCongr e) id) = _
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

omit [Fintype H] [Fintype I] in
/-- Reindexing keeps the Gram channel Hermitian. -/
theorem reindexedGramChannel_hermitian (e : H ≃ I) (U : Matrix (I×I) Z ℂ) (mass : ℕ)
    (hermitian : (normalizedGramChannel U mass).IsHermitian) :
    (normalizedGramChannel (reindexedKrausFactor e U) mass).IsHermitian := by
  rw [normalizedGramChannel_reindexedKrausFactor]
  change (((normalizedGramChannel U mass).submatrix _ _)ᴴ) = _
  rw [Matrix.conjTranspose_submatrix,show (normalizedGramChannel U mass)ᴴ = _ from hermitian]

/-- Reindexing keeps the Gram channel idempotent. -/
theorem reindexedGramChannel_idempotent (e : H ≃ I) (U : Matrix (I×I) Z ℂ) (mass : ℕ)
    (projection : IsIdempotentElem (normalizedGramChannel U mass)) :
    IsIdempotentElem (normalizedGramChannel (reindexedKrausFactor e U) mass) := by
  let T := normalizedGramChannel U mass
  let f := e.prodCongr e
  change (T.submatrix f f) * (T.submatrix f f) = T.submatrix f f
  rw [Matrix.submatrix_mul_equiv _ _ _ f _,show T*T=T from projection.eq]

end SymPlGH
