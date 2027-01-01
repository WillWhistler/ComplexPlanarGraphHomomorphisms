module

public import SymPlGH.Core.OpeningRightAction

/-!
# The tensorator and the inverse word passage on tensors

The tensorator applies the right base action to the first
factor and the base of the second factor. With a successive
inverse passage the right action on a word is read by first
contracting the passage over its last carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S K X Y : Type*} [CommRing S]
  [AddCommGroup K] [Module S K] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- The opening tensorator with the two carriers grouped after the base. -/
def openingTensoratorMap (act : (K ⊗[S] X) ⊗[S] K →ₗ[S] K ⊗[S] X) :
    (K ⊗[S] X) ⊗[S] (K ⊗[S] Y) →ₗ[S] K ⊗[S] (X ⊗[S] Y) :=
  (TensorProduct.assoc S K X Y).toLinearMap ∘ₗ openingTensoratorLinearMap act

/-- On `u ⊗ (a ⊗ y)`, the opening tensorator map applies `act` to `u ⊗ a` and reassociates the
    result with `y`. -/
@[simp]
theorem openingTensoratorMap_tmul (act : (K ⊗[S] X) ⊗[S] K →ₗ[S] K ⊗[S] X)
    (u : K ⊗[S] X) (a : K) (y : Y) :
    openingTensoratorMap act (u ⊗ₜ[S] (a ⊗ₜ[S] y)) =
      TensorProduct.assoc S K X Y (act (u ⊗ₜ[S] a) ⊗ₜ[S] y) := by
  simp [openingTensoratorMap]

/-- The right base action calculated from the supplied inverse
passage. The passage is used only as a linear map. -/
def openingRightActionFromInverse (mul : K ⊗[S] K →ₗ[S] K)
    (inv : X ⊗[S] K →ₗ[S] K ⊗[S] X) :
    (K ⊗[S] X) ⊗[S] K →ₗ[S] K ⊗[S] X :=
  regularLeftAction mul ∘ₗ TensorProduct.map LinearMap.id inv ∘ₗ
    (TensorProduct.assoc S K X K).toLinearMap

/-- The right action built from `inv` sends `(a ⊗ x) ⊗ b` to the regular left action of `a` on `inv
    (x ⊗ b)`. -/
@[simp]
theorem openingRightActionFromInverse_tmul (mul : K ⊗[S] K →ₗ[S] K)
    (inv : X ⊗[S] K →ₗ[S] K ⊗[S] X) (a b : K) (x : X) :
    openingRightActionFromInverse mul inv ((a ⊗ₜ[S] x) ⊗ₜ[S] b) =
      regularLeftAction mul (a ⊗ₜ[S] inv (x ⊗ₜ[S] b)) := by
  simp [openingRightActionFromInverse]

end SymPlGH.CopyPartition
