module

public import SymPlGH.Core.RestrictedMatrixAdjoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Acting on an opened carrier

On the support of the regular base projection, a map on
the carrier acts by the identity on the base. These maps
preserve composition, identities and adjoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker InnerProductSpace

variable {U X Y Z : Type*} [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The regular support on the opened carrier. -/
abbrev openedCarrierSupport (P : Matrix U U ℂ) (X : Type*) [DecidableEq X] :
    Matrix (U × X) (U × X) ℂ :=
  P ⊗ₖ (1 : Matrix X X ℂ)

/-- The space of supported opened carrier vectors. -/
abbrev openedCarrierRange (P : Matrix U U ℂ) (X : Type*) [Fintype X] [DecidableEq X] :=
  (openedCarrierSupport P X).toEuclideanLin.range

theorem openedCarrier_lands (P : Matrix U U ℂ) (idem : P * P = P)
    (M : Matrix Y X ℂ) (x : EuclideanSpace ℂ (U × X)) :
    (P ⊗ₖ M).toEuclideanLin x ∈ openedCarrierRange P Y := by
  apply matrix_mem_range_of_support
  rw [openedCarrierSupport, ← Matrix.mul_kronecker_mul, idem, Matrix.one_mul]

/-- Apply a carrier operator on the second factor of the
opened carrier, with the supported base unchanged. -/
def openedCarrierMap (P : Matrix U U ℂ) (idem : P * P = P)
    (M : Matrix Y X ℂ) : openedCarrierRange P X →ₗ[ℂ] openedCarrierRange P Y :=
  restrictedMatrixLinearMap (P ⊗ₖ M) _ _ (fun x => openedCarrier_lands P idem M x)

/-- The opened carrier map acts by `P ⊗ M`. -/
@[simp]
theorem openedCarrierMap_apply (P : Matrix U U ℂ) (idem : P * P = P)
    (M : Matrix Y X ℂ) (x : openedCarrierRange P X) :
    (openedCarrierMap P idem M x : EuclideanSpace ℂ (U × Y)) = (P ⊗ₖ M).toEuclideanLin x :=
  rfl

end SymPlGH.CopyPartition
