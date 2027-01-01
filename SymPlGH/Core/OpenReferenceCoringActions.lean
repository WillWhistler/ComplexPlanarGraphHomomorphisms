module

public import SymPlGH.Core.OpeningRightAction
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The actions on the typed completion of a coupon

The outside reference acts on the first factor. On the right,
multiplication passes through the input crossing to the reference
after the coupon. The return crossing reads the right action there.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S A B X Y : Type*} [CommRing S]
  [Ring A] [Algebra S A] [Ring B] [Algebra S B]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- Move the right reference to the left through the actual inverse
passage before multiplying it into the outside reference. -/
def openCoringRightAction (pass : A ⊗[S] X ≃ₗ[S] X ⊗[S] B) :
    (A ⊗[S] X) ⊗[S] B →ₗ[S] A ⊗[S] X :=
  regularLeftAction (LinearMap.mul' S A) ∘ₗ TensorProduct.map LinearMap.id pass.symm.toLinearMap ∘ₗ
    (TensorProduct.assoc S A X B).toLinearMap

/-- On `(a ⊗ x) ⊗ b`, the right action of the open coring is the regular left action of `a` on
    `pass⁻¹ (x ⊗ b)`. -/
@[simp] theorem openCoringRightAction_tmul (pass : A ⊗[S] X ≃ₗ[S] X ⊗[S] B)
    (a : A) (x : X) (b : B) :
    openCoringRightAction pass ((a ⊗ₜ[S] x) ⊗ₜ[S] b) =
      regularLeftAction (LinearMap.mul' S A) (a ⊗ₜ[S] pass.symm (x ⊗ₜ[S] b)) := by
  simp [openCoringRightAction]

/-- Pass the inner reference through the source, apply the original
coupon, and multiply the returned reference into the outside one. -/
def openCoringCompletion (before : A ⊗[S] X ≃ₗ[S] X ⊗[S] B)
    (after : A ⊗[S] Y ≃ₗ[S] Y ⊗[S] B) (coupon : X →ₗ[S] Y) :
    A ⊗[S] (A ⊗[S] X) →ₗ[S] A ⊗[S] Y :=
  regularLeftAction (LinearMap.mul' S A) ∘ₗ TensorProduct.map LinearMap.id
    (after.symm.toLinearMap ∘ₗ TensorProduct.map coupon LinearMap.id ∘ₗ before.toLinearMap)

/-- On `a ⊗ v`, the open coring completion is the regular left action of `a` on `after⁻¹ ((coupon ⊗
    id) (before v))`. -/
@[simp] theorem openCoringCompletion_tmul
    (before : A ⊗[S] X ≃ₗ[S] X ⊗[S] B) (after : A ⊗[S] Y ≃ₗ[S] Y ⊗[S] B)
    (coupon : X →ₗ[S] Y) (a : A) (v : A ⊗[S] X) :
    openCoringCompletion before after coupon (a ⊗ₜ[S] v) =
      regularLeftAction (LinearMap.mul' S A)
        (a ⊗ₜ[S] after.symm (TensorProduct.map coupon LinearMap.id (before v))) := by
  simp [openCoringCompletion]

end SymPlGH.CopyPartition
