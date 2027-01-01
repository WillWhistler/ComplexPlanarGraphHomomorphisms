module

public import SymPlGH.Core.OpeningBalancedTensorProduct

/-!
# Balancing on a projected source

Restrict the balancing differences to vectors in the supports of
the first opened carrier and of the base. Inside the supported
source, those differences still generate the full kernel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S K X Y : Type*} [CommRing S]
  [AddCommGroup K] [Module S K] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- Place the support projections on the first opened carrier
and on the base factor of the second one. -/
def projectOpeningSource (first : X →ₗ[S] X) (base : K →ₗ[S] K) :
    X ⊗[S] (K ⊗[S] Y) →ₗ[S] X ⊗[S] (K ⊗[S] Y) :=
  TensorProduct.map first (TensorProduct.map base LinearMap.id)

/-- The projection of an opening source sends `x ⊗ (a ⊗ y)` to `first x ⊗ (base a ⊗ y)`. -/
@[simp] theorem projectOpeningSource_tmul (first : X →ₗ[S] X) (base : K →ₗ[S] K)
    (x : X) (a : K) (y : Y) :
    projectOpeningSource first base (x ⊗ₜ[S] (a ⊗ₜ[S] y)) =
      first x ⊗ₜ[S] (base a ⊗ₜ[S] y) := by
  simp [projectOpeningSource]

end SymPlGH.CopyPartition
