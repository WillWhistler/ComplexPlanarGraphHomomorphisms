module

public import SymPlGH.Core.TransportedKrausFactor

/-!
# Orthogonal Gram projections in unitary coordinates

Transporting the Kraus matrices through a unitary chart preserves
orthogonal projection onto the corresponding matrix algebra.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {I H Z : Type*} [Fintype I] [Fintype H] [Fintype Z]

/-- Transport keeps the Gram channel Hermitian. -/
theorem transportedGramChannel_hermitian
    (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ) (mass : ℕ)
    (herm : (normalizedGramChannel U mass).IsHermitian) :
    (normalizedGramChannel (transportedKrausFactor W U) mass).IsHermitian := by
  change (normalizedGramChannel (transportedKrausFactor W U) mass)ᴴ = _
  rw [normalizedGramChannel_adjoint,adjointAdjacentFactor_transportedKrausFactor]
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  change entries (applyNormalizedGramChannel (transportedKrausFactor W (adjointAdjacentFactor U)) mass X) =
    entries (applyNormalizedGramChannel (transportedKrausFactor W U) mass X)
  rw [apply_transportedKrausFactor,apply_transportedKrausFactor]
  have same := (normalizedGramChannel_adjoint U mass).symm.trans herm
  simp only [applyNormalizedGramChannel,same]

variable [DecidableEq H]

/-- Transport by an isometry keeps the Gram channel idempotent. -/
theorem transportedGramChannel_idempotent
    (W : Matrix I H ℂ) (U : Matrix (H × H) Z ℂ) (mass : ℕ)
    (iso : Wᴴ * W = 1) (idem : IsIdempotentElem (normalizedGramChannel U mass)) :
    IsIdempotentElem (normalizedGramChannel (transportedKrausFactor W U) mass) := by
  let T := normalizedGramChannel (transportedKrausFactor W U) mass
  let op := applyNormalizedGramChannel (transportedKrausFactor W U) mass
  let act := applyNormalizedGramChannel U mass
  change T*T = T
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec]
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  change entries (op (op X)) = entries (op X)
  have comp (Y : Matrix H H ℂ) : act (act Y) = act Y := by
    ext i j
    change (normalizedGramChannel U mass *ᵥ (normalizedGramChannel U mass *ᵥ entries Y)) (i,j) = _
    rw [Matrix.mulVec_mulVec,idem.eq]
    rfl
  have inside (Y : Matrix H H ℂ) : Wᴴ * (W * Y * Wᴴ) * W = Y := by
    calc
      _ = (Wᴴ*W) * Y * (Wᴴ*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso,Matrix.one_mul,Matrix.mul_one]
  have read (Y) : op Y = W * act (Wᴴ * Y * W) * Wᴴ := apply_transportedKrausFactor W U mass Y
  rw [read (op X),read X,inside,comp]

omit [Fintype H] [Fintype Z] [DecidableEq H] in
/-- A Hermitian projection is uniquely determined by its fixed
vectors. -/
theorem eq_of_hermitianProjection_same_fixed
    (E T : Matrix I I ℂ)
    (he : E.IsHermitian) (ht : T.IsHermitian)
    (pe : IsIdempotentElem E) (pt : IsIdempotentElem T)
    (fixed : ∀ v : I → ℂ, E *ᵥ v = v ↔ T *ᵥ v = v) : E = T := by
  have forward : E*T = T := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec]
    exact (fixed (T *ᵥ v)).mpr (by rw [Matrix.mulVec_mulVec,pt.eq])
  have backward : T*E = E := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec]
    exact (fixed (E *ᵥ v)).mp (by rw [Matrix.mulVec_mulVec,pe.eq])
  have transpose := congrArg Matrix.conjTranspose forward
  rw [Matrix.conjTranspose_mul,show Eᴴ = E from he,show Tᴴ = T from ht,backward] at transpose
  exact transpose

end SymPlGH
