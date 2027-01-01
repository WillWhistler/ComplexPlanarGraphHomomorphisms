module

public import SymPlGH.Core.MixedProbeCableSpan

/-!
# The Kraus span of a normalized channel

The range of the conjugated Choi matrix is the actual Kraus
span in physical matrix-entry order. Positive changes of the
Gram normalization leave the range intact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix ComplexOrder

variable {I Z : Type*} [Fintype I] [Fintype Z]

private theorem gram_range {J : Type*} [Fintype J] (F : Matrix I J ℂ) :
    LinearMap.range (F * Fᴴ).mulVecLin = LinearMap.range F.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    rw [Matrix.rank_self_mul_conjTranspose]

omit [Fintype I] in
/-- The coefficient-conjugated Choi table gives the Gram
of Kraus columns in the original matrix-entry order. -/
theorem normalizedChoi_conjugate_gram (U : Matrix (I × I) Z ℂ) (mass : ℕ) :
    (adjacentChoiOperator (normalizedGramChannel U mass)).map (starRingEnd ℂ) =
      ((mass : ℂ)⁻¹) • (krausColumnFactor U * (krausColumnFactor U)ᴴ) := by
  have conjugated : (adjointAdjacentFactor U).map (starRingEnd ℂ) = krausColumnFactor U := by
    ext p z
    exact star_star _
  have scaled (T : Matrix (I × I) (I × I) ℂ) :
      (((mass : ℂ)⁻¹) • T).map (starRingEnd ℂ) = ((mass : ℂ)⁻¹) • T.map (starRingEnd ℂ) := by
    ext p q
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, starRingEnd_apply,
      star_mul, star_inv₀, star_natCast, mul_comm]
  rw [adjacentChoiOperator_normalizedGramChannel, scaled, Matrix.map_mul,
    Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl), conjugated]

/-- The physical Kraus span is recovered from the channel's
conjugated Choi table without choosing a minimal factor. -/
theorem krausColumnSpan_eq_range_choi (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass) :
    krausColumnSpan U =
      LinearMap.range ((adjacentChoiOperator (normalizedGramChannel U mass)).map (starRingEnd ℂ)).mulVecLin := by
  rw [krausColumnSpan, ← Matrix.range_mulVecLin, normalizedChoi_conjugate_gram]
  let F := krausColumnFactor U * (krausColumnFactor U)ᴴ
  have map : (((mass : ℂ)⁻¹) • F).mulVecLin = ((mass : ℂ)⁻¹) • F.mulVecLin := by
    apply LinearMap.ext
    intro v
    exact Matrix.smul_mulVec _ F v
  change _ = LinearMap.range (((mass : ℂ)⁻¹) • F).mulVecLin
  rw [map, LinearMap.range_smul _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr positive.ne')), gram_range]

/-- Equal channels at positive masses have the same physical
Kraus span, even if their lists of columns differ. -/
theorem krausColumnSpan_eq_of_channel_eq {Y : Type*} [Fintype Y]
    (U : Matrix (I × I) Z ℂ) (V : Matrix (I × I) Y ℂ)
    {m n : ℕ} (mPositive : 0 < m) (nPositive : 0 < n)
    (same : normalizedGramChannel U m = normalizedGramChannel V n) :
    krausColumnSpan U = krausColumnSpan V := by
  rw [krausColumnSpan_eq_range_choi U mPositive, krausColumnSpan_eq_range_choi V nPositive, same]

end SymPlGH.CopyPartition
