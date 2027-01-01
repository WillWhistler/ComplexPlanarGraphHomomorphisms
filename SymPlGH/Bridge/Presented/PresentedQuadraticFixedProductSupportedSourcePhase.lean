module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductSupportedSmith
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductCosetWordRealization

/-!
# Physical source phases on the mixed-order Smith support

The scaled common-modulus encoder is injective and additive, so its
image is additively equivalent to the original fixed-product group
assignment space. Source edge and vertex quadratic phases pull back
through this equivalence. This identifies the source phase without
asking it to extend to all common-modulus vectors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open FiniteNetworkCyclicSmith

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- Exact additive equivalence between physical assignments and their
scaled common-modulus coefficient vectors at a printed Smith width. -/
noncomputable def physicalSupportEquiv
    (edgeCount : ℕ) (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount) :
    (Fin edgeCount → G) ≃+
      (C.typedAssignmentCosetHom edgeCount coset hwidth).range :=
  AddMonoidHom.ofInjective
    (C.typedAssignmentCosetHom_injective edgeCount coset hwidth)

end FixedAffineProductPresentation

end SymPlGH.Bridge
