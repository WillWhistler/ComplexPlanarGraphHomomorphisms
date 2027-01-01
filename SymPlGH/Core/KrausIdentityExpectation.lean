module

public import SymPlGH.Core.KrausChannelIntertwining
public import SymPlGH.Core.ChannelPartialIsometry

/-!
# A channel with the identity in its occupied Kraus span

At a fixed point of the initial return the channel transports
a matrix through every Kraus line. If that span contains the
identity, the channel fixes the matrix. A projected initial
return then makes the channel an orthogonal expectation.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]

/-- The channel is its initial projection when the Kraus span
contains the identity and the initial return is idempotent. -/
theorem normalizedGramChannel_eq_return_of_identity_in_krausSpan
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (initial : IsIdempotentElem ((normalizedGramChannel U mass)ᴴ * normalizedGramChannel U mass))
    (identity : (1 : Matrix I I ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus U))) :
    normalizedGramChannel U mass =
      (normalizedGramChannel U mass)ᴴ * normalizedGramChannel U mass := by
  let T := normalizedGramChannel U mass
  let E := Tᴴ * T
  have stored : T * E = T := mul_adjointProduct_eq_of_idempotent T initial
  have fixed (X : Matrix I I ℂ) (inRange : E *ᵥ entries X = entries X) :
      applyNormalizedGramChannel U mass X = X := by
    let Y := applyNormalizedGramChannel U mass X
    have slide (B : Matrix I I ℂ) (mem : B ∈ Submodule.span ℂ (Set.range (adjacentKraus U))) :
        Y * B = B * X := by
      induction mem using Submodule.span_induction with
      | mem b h =>
        obtain ⟨i,rfl⟩ := h
        exact normalizedGramChannel_initialIntertwine U positive forward backward X inRange i
      | zero => rw [Matrix.mul_zero,Matrix.zero_mul]
      | add a b _ _ ia ib => rw [Matrix.mul_add,Matrix.add_mul,ia,ib]
      | smul c b _ ib => rw [Matrix.mul_smul,Matrix.smul_mul,ib]
    simpa only [Matrix.mul_one,Matrix.one_mul] using slide 1 identity
  change T = E
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun i j => (E *ᵥ v) (i,j)
  have inRange : E *ᵥ entries X = entries X := by
    change E *ᵥ (E *ᵥ v) = E *ᵥ v
    rw [Matrix.mulVec_mulVec,show E*E=E from initial.eq]
  have equality := congrArg entries (fixed X inRange)
  change T *ᵥ (E *ᵥ v) = E *ᵥ v at equality
  rwa [Matrix.mulVec_mulVec,stored] at equality

end SymPlGH
