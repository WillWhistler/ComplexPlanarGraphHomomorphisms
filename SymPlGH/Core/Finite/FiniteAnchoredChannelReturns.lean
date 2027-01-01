module

public import SymPlGH.Core.ChannelPartialIsometry
public import SymPlGH.Core.OnePortGramProjection

/-!
# Anchored channel returns at a fixed boundary

A nonzero fixed vector determines the scale of a positive
projective return. Finite rays of its positive powers then force the
return of a channel and its mate to be an orthogonal projection.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- A positive semidefinite matrix with a nonzero fixed vector has
no free scalar in its projective power relation. -/
theorem psd_idempotent_of_finite_fixed_powerRays
    (G : Matrix I I ℂ) (positive : G.PosSemidef) (v : I → ℂ)
    (live : v ≠ 0) (fixed : G *ᵥ v = v)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ (G ^ (n + 1)))).Finite) :
    IsIdempotentElem G := by
  have nonzero : G ≠ 0 := by
    intro zero
    rw [zero,Matrix.zero_mulVec] at fixed
    exact live fixed.symm
  obtain ⟨m,_,P,_,projection,_,equals⟩ :=
    exists_projector_of_finite_psd_powerRays G positive nonzero finite
  have square : G * G = (m : ℂ) • G := by
    nth_rw 1 2 [equals]
    rw [Matrix.smul_mul,Matrix.mul_smul,projection.eq,equals]
  have anchor := congrArg (fun B : Matrix I I ℂ => B *ᵥ v) square
  rw [← Matrix.mulVec_mulVec, fixed, Matrix.smul_mulVec, fixed] at anchor
  have cancel : ((m : ℂ) - 1) • v = 0 := by rw [sub_smul,one_smul,← anchor,sub_self]
  have one : (m : ℂ) = 1 := sub_eq_zero.mp ((smul_eq_zero.mp cancel).resolve_right live)
  rw [IsIdempotentElem, square, one, one_smul]

/-- Trace preservation and unitality fix the identity in both
directions. Finite rays of one actual return imply both projections
needed in the anchored-channel argument. -/
theorem channel_returns_of_finite_fixed_powerRays [DecidableEq J]
    (T : Matrix J I ℂ) (u : I → ℂ) (v : J → ℂ) (live : u ≠ 0)
    (forward : T *ᵥ u = v) (backward : Tᴴ *ᵥ v = u)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ ((Tᴴ*T) ^ (n + 1)))).Finite) :
    IsIdempotentElem (Tᴴ * T) ∧ IsIdempotentElem (T * Tᴴ) := by
  have fixed : (Tᴴ*T) *ᵥ u = u := by rw [← Matrix.mulVec_mulVec,forward,backward]
  have idempotent := psd_idempotent_of_finite_fixed_powerRays (Tᴴ*T)
    (Matrix.posSemidef_conjTranspose_mul_self T) u live fixed finite
  exact ⟨idempotent,finalProjection_idempotent_of_initial T idempotent⟩

end SymPlGH
