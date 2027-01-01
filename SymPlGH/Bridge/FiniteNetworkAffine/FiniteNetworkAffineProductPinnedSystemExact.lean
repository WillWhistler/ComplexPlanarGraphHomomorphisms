module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialSystemProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductRowSemantics
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOptionalPinRows

/-!
# Combined affine-product system and physical optional pins

The system appends common-modulus rows for physical non-affine pins to
the certified affine coupon rows. On a canonical physical label word,
its exact solutions are the conjunction of the two original predicates.
The rows remain a pure semantic construction here; a source-paid
official printer and solver composition are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkCyclicSmith

/-- Append physical optional-pin rows to the certified affine product system. -/
noncomputable def FixedAffineProductPaletteCertificate.officialPinnedSystem
    {d : ℕ} {P : Presentation d}
    {G : Type*} [AddCommGroup G] [Fintype G]
    {nonAffine : Coupon P → Prop}
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P)
    (equations : List (Option (ℕ × ℕ))) : SystemWord :=
  let base := C.officialSystem leftMask rightMask input
  (base.1, base.2 ++
    C.product.optionalPinRowsWord C.affine.basis
      input.val.edgeCount equations)

end SymPlGH.Bridge
