module

public import SymPlGH.Core.RegularOpeningBimoduleRead
public import SymPlGH.Core.OpeningBalancedTensorProduct

/-!
# The right action of the base through a carrier passage

Moving two base elements past a carrier in succession agrees
with moving their product when the inverse passage is natural
for multiplication. This gives the associative right action
used in the balanced opening.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S K X : Type*} [CommRing S]
  [AddCommGroup K] [Module S K] [AddCommGroup X] [Module S X]

/-- Right multiplication on the opened carrier. -/
def openingRightActionLinearMap (mul : K ⊗[S] K →ₗ[S] K)
    (pass : K ⊗[S] X ≃ₗ[S] X ⊗[S] K) :
    (K ⊗[S] X) ⊗[S] K →ₗ[S] K ⊗[S] X :=
  regularRightTransport mul pass ∘ₗ (TensorProduct.assoc S K X K).toLinearMap

/-- The opening right action sends `(a ⊗ x) ⊗ b` to the regular left action of `a` on `pass⁻¹ (x ⊗
    b)`. -/
@[simp] theorem openingRightActionLinearMap_tmul
    (mul : K ⊗[S] K →ₗ[S] K) (pass : K ⊗[S] X ≃ₗ[S] X ⊗[S] K) (a b : K) (x : X) :
    openingRightActionLinearMap mul pass ((a ⊗ₜ[S] x) ⊗ₜ[S] b) =
      regularLeftAction mul (a ⊗ₜ[S] pass.symm (x ⊗ₜ[S] b)) := by
  simp [openingRightActionLinearMap, regularRightTransport, regularLeftAction]

/-- The regular left action sends `a ⊗ (b ⊗ x)` to `mul (a ⊗ b) ⊗ x`. -/
@[simp] theorem regularLeftAction_tmul
    (mul : K ⊗[S] K →ₗ[S] K) (a b : K) (x : X) :
    regularLeftAction mul (a ⊗ₜ[S] (b ⊗ₜ[S] x)) = mul (a ⊗ₜ[S] b) ⊗ₜ[S] x := by
  simp [regularLeftAction]

variable {Y : Type*} [AddCommGroup Y] [Module S Y]

end SymPlGH.CopyPartition
