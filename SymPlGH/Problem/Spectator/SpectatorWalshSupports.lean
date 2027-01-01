module

public import SymPlGH.Problem.Spectator.SpectatorWalshHadamard
public import SymPlGH.Problem.RouteSOddSupportEntrance

/-!
# The paid support pair on the unscaled Walsh core

The diagonal Walsh mask is an exact eigenvector. A tag-one mark and
its one-edge response both retain this mask, with the literal scalar
two on the response. The resulting pair lives on the four-state core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.Spectator

open Matrix
open scoped Classical Matrix BigOperators

variable {q period : ℕ} {P : Presentation q q} (R : ResiduePalette P) (positive : 0 < period)

set_option backward.isDefEq.respectTransparency false in
/-- A proper tag-one pair stays proper after a nonzero edge scaling. -/
theorem HasProperTagOnePair.edgeScaled
    (pair : HasProperTagOnePair R) (factor : P.field.K) (live : factor ≠ 0) :
    HasProperTagOnePair (R.edgeScaled factor) := by
  let B : Matrix (Fin q) (Fin q) P.field.K := P.block
  rcases pair with ⟨a,grade,markLive,proper,responseLive,⟨y,inactive⟩⟩ |
    ⟨a,grade,markLive,proper,responseLive,⟨x,inactive⟩⟩
  · let f := P.leftFields.get a
    have response : f ᵥ* (factor • B) = factor • (f ᵥ* B) := Matrix.vecMul_smul _ _ _
    left
    refine ⟨a,grade,markLive,proper,?_,y,?_⟩
    · change f ᵥ* (factor • B) ≠ 0
      rw [response]
      exact smul_ne_zero live responseLive
    · change (f ᵥ* (factor • B)) y = 0
      rw [response,Pi.smul_apply]
      change factor * (f ᵥ* B) y = 0
      rw [show (f ᵥ* B) y = 0 from inactive,mul_zero]
  · let f := P.rightFields.get a
    have response : (factor • B) *ᵥ f = factor • (B *ᵥ f) := Matrix.smul_mulVec _ _ _
    right
    refine ⟨a,grade,markLive,proper,?_,x,?_⟩
    · change (factor • B) *ᵥ f ≠ 0
      rw [response]
      exact smul_ne_zero live responseLive
    · change ((factor • B) *ᵥ f) x = 0
      rw [response,Pi.smul_apply]
      change factor * (B *ᵥ f) x = 0
      rw [show (B *ᵥ f) x = 0 from inactive,mul_zero]

open SymPlGH.TwoSorted.TwinPhaseCompletionData

variable {S : ResiduePalette P} {D : FramedProductData P S} {entry : ℕ}
  (C : FramedCyclicPresentation D entry)

end SymPlGH.TwoSorted.Spectator
