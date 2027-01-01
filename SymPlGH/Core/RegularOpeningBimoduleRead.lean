module

public import SymPlGH.Core.RegularOpeningPassageRead

/-!
# The regular slot maps preserve both base actions

Associativity gives the left action identity. Passage naturality
along the slot map turns the transported right multiplication
into the right action on the regular algebra using its braided
commutativity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition
open scoped TensorProduct

variable {S K D : Type*} [CommSemiring S]
  [AddCommMonoid K] [Module S K] [AddCommMonoid D] [Module S D]

/-- The base acts on the first tensor factor of the opened carrier. -/
def regularLeftAction (mul : K ⊗[S] K →ₗ[S] K) :
    K ⊗[S] (K ⊗[S] D) →ₗ[S] K ⊗[S] D :=
  TensorProduct.map mul LinearMap.id ∘ₗ (TensorProduct.assoc S K K D).symm.toLinearMap

end SymPlGH.CopyPartition
