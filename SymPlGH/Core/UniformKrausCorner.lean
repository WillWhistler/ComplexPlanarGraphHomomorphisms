module

public import SymPlGH.Core.NormalizedKrausChannel

/-!
# The uniform corner of a Kraus channel

A common right eigenline gives the channel's action on every
matrix with that fixed right leg. The action is the corresponding
weighted Kraus sum on the free left leg.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix ChannelProjection
open scoped Matrix Classical

variable {I X : Type*} [Fintype I] [Fintype X]

/-- On the rank-one matrices with right leg `eta`, transport
of that leg reads a weighted sum on the arbitrary left leg. -/
theorem normalizedGramChannel_rankOneCorner
    (U : Matrix (I × I) X ℂ) (mass : ℕ) (eta : I → ℂ) (lambda : X → ℂ)
    (line : ∀ z, adjacentKraus U z *ᵥ eta = lambda z • eta) (v : I → ℂ) :
    normalizedGramChannel U mass *ᵥ entries (vecMulVec v (star eta)) =
      entries (vecMulVec
        (((mass : ℂ)⁻¹ • ∑ z, star (lambda z) • adjacentKraus U z) *ᵥ v) (star eta)) := by
  rw [normalizedGramChannel_kraus]
  congr 1
  have summand (z : X) : adjacentKraus U z * (vecMulVec v (star eta) * (adjacentKraus U z)ᴴ) =
      star (lambda z) • vecMulVec (adjacentKraus U z *ᵥ v) (star eta) := by
    rw [Matrix.vecMulVec_mul,Matrix.mul_vecMulVec,Matrix.vecMul_conjTranspose,star_star,
      line,star_smul,Matrix.vecMulVec_smul]
  simp only [summand,Matrix.smul_mulVec,Matrix.sum_mulVec]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,
    Pi.smul_apply,Finset.sum_apply]
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_assoc]

end SymPlGH
