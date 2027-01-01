module

public import SymPlGH.Core.KrausChannelAlgebraEquiv
public import SymPlGH.Core.SplitStarRepresentationIntertwiner
public import SymPlGH.Core.ChannelPartialIsometry

/-!
# A unitary verification chart of a normalized channel

The trace-preserving equivalence of the two fixed algebras
has a spatial implementation. When the initial return is a
projection, the entire channel is that return followed by the
unitary conjugation.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
  (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
  (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)

local notation "T" => normalizedGramChannel U mass

include positive forward backward in
/-- The verified star-algebra equivalence is implemented by a
unitary on the physical colour space. -/
theorem normalizedGramChannel_exists_spatialOnReturn :
    ∃ W : Matrix I I ℂ, Wᴴ*W=1 ∧ W*Wᴴ=1 ∧
      ∀ X : Matrix I I ℂ, (Tᴴ*T) *ᵥ entries X = entries X →
        applyNormalizedGramChannel U mass X = W*X*Wᴴ := by
  let B := initialKrausAlgebra U
  let D := initialKrausAlgebra (adjointAdjacentFactor U)
  let e := normalizedGramChannelReturnAlgebraEquiv U positive forward backward
  let rho : B →ₐ[ℂ] Matrix I I ℂ := B.toSubalgebra.val
  let sigma : B →ₐ[ℂ] Matrix I I ℂ := D.toSubalgebra.val.comp e.toAlgEquiv.toAlgHom
  have adjoint (X : B) : ∃ Y : B, rho Y = (rho X)ᴴ ∧ sigma Y = (sigma X)ᴴ := by
    refine ⟨star X,rfl,?_⟩
    change (e (star X)).1 = ((e X).1)ᴴ
    rw [map_star]
    rfl
  obtain ⟨W,iso,coiso,read⟩ := CopyPartition.exists_unitary_of_starRepresentation_sameTrace
    rho sigma Subtype.val_injective (Subtype.val_injective.comp e.injective) adjoint
    (fun X => (normalizedGramChannel_returnAlgebraEquiv_trace U positive forward backward X).symm)
  refine ⟨W,iso,coiso,fun X h => ?_⟩
  exact read ⟨X,(normalizedGramChannel_initialFixed_iff U positive forward backward X).mp h⟩

include positive forward backward in
/-- The channel factors through its own initial return, followed
by the same unitary conjugation at every input matrix. -/
theorem normalizedGramChannel_exists_spatialFactorization
    (initial : IsIdempotentElem (Tᴴ*T)) :
    ∃ W : Matrix I I ℂ, Wᴴ*W=1 ∧ W*Wᴴ=1 ∧
      ∀ X : Matrix I I ℂ,
        applyNormalizedGramChannel U mass X =
          W * (Matrix.of fun i j => (((Tᴴ*T) *ᵥ entries X) (i,j))) * Wᴴ := by
  obtain ⟨W,iso,coiso,read⟩ := normalizedGramChannel_exists_spatialOnReturn U positive forward backward
  refine ⟨W,iso,coiso,fun X => ?_⟩
  let Y : Matrix I I ℂ := Matrix.of fun i j => (((Tᴴ*T) *ᵥ entries X) (i,j))
  have kept : (Tᴴ*T) *ᵥ entries Y = entries Y := by
    change (Tᴴ*T) *ᵥ ((Tᴴ*T) *ᵥ entries X) = _
    rw [Matrix.mulVec_mulVec,initial.eq]
    rfl
  have same : applyNormalizedGramChannel U mass X = applyNormalizedGramChannel U mass Y := by
    ext i j
    change (T *ᵥ entries X) (i,j) = (T *ᵥ ((Tᴴ*T) *ᵥ entries X)) (i,j)
    rw [Matrix.mulVec_mulVec,mul_adjointProduct_eq_of_idempotent T initial]
  exact same.trans (read Y kept)

end SymPlGH
