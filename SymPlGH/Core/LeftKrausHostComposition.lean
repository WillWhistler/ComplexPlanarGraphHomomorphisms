module

public import SymPlGH.Core.LeftKrausHostTransport

/-!
# Saturating a spatial Kraus channel

Postcomposition by one host matrix acts after the common
expectation. Absorption of that expectation by the initial
channel keeps the same spatial implementing matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open ChannelProjection Matrix
open scoped Matrix Classical

variable {I Z Y : Type*} [Fintype I] [Fintype Z] [Fintype Y]

/-- If the channel of `(U, m)` followed by that of `(V, n)` equals the channel of `(V, n)`, the
    same holds with `U` and `V` replaced by their left Kraus factors by `W`, the result being the
    channel of the left Kraus factor of `V`. -/
theorem normalizedGramChannel_leftKraus_mul_of_absorbs
    (W : Matrix I I ℂ) (U : Matrix (I × I) Z ℂ) (V : Matrix (I × I) Y ℂ)
    (m n : ℕ)
    (absorbs : normalizedGramChannel U m * normalizedGramChannel V n = normalizedGramChannel V n) :
    normalizedGramChannel (leftKrausFactor W U) m * normalizedGramChannel V n =
      normalizedGramChannel (leftKrausFactor W V) n := by
  apply Matrix.mulVec_injective
  funext v p
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  have entriesX : entries X = v := by
    funext ⟨i,j⟩
    rfl
  rw [← entriesX, ← Matrix.mulVec_mulVec]
  let Y₀ := applyNormalizedGramChannel V n X
  have fixed : applyNormalizedGramChannel U m Y₀ = Y₀ := by
    have read : normalizedGramChannel U m *ᵥ (normalizedGramChannel V n *ᵥ entries X) =
        normalizedGramChannel V n *ᵥ entries X := by
      rw [Matrix.mulVec_mulVec, absorbs]
    ext i j
    exact congrFun read (i,j)
  change applyNormalizedGramChannel (leftKrausFactor W U) m Y₀ p.1 p.2 =
    applyNormalizedGramChannel (leftKrausFactor W V) n X p.1 p.2
  rw [apply_leftKrausFactor, apply_leftKrausFactor, fixed]

end SymPlGH
