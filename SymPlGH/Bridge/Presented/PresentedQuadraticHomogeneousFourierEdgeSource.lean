module

public import SymPlGH.Problem.FixedProductQuadraticGraphPacketProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductGraphEdgePacket
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductPinRows
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalValue
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductLabels

@[expose] public section

noncomputable section

/-!
# A homogeneous product source for the quadratic Gauss-circulant edge

For a fixed product `(ZMod modulus)^rank`, the common-modulus
presentation has scale one. Consequently the two ordered endpoint
coordinate blocks reconstruct the two states exactly, including when
the graph edge is a loop. This is the source-coordinate step for the
gauged Fourier interaction `K(x,y) = scalar * rho (x+y)`. The source still supplies the quadratic law of `rho` and its
exact fixed-field values.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open scoped Classical BigOperators

/-- The direct-product presentation has no common-modulus scaling. -/
def homogeneousProductPresentation (modulus rank : ℕ)
    (hmod : 0 < modulus) :
    FixedAffineProductPresentation (Fin rank → ZMod modulus) where
  factorCount := rank
  order := fun _ => modulus
  orderPositive := fun _ => hmod
  coordinates := AddEquiv.refl _
  commonModulus := modulus
  commonPositive := hmod
  sourceScale := fun _ => 1
  sourceFactor := fun _ => by simp

/-- The fixed coordinate row is the canonical residue vector. -/
@[simp] theorem homogeneousProductPresentation_stateRow
    (modulus rank : ℕ) (hmod : 0 < modulus)
    (state : Fin rank → ZMod modulus) :
    (homogeneousProductPresentation modulus rank hmod).stateRow state =
      List.ofFn fun i : Fin rank => (state i).val := by
  simp [FixedAffineProductPresentation.stateRow,
    FixedAffineProductPresentation.encodedCoordinate,
    homogeneousProductPresentation]
  rfl

end SymPlGH.Bridge
