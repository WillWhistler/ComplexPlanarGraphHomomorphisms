/-
Copied from `planar-homomorphisms-lean/PlanarHom/PositivePottsFoundationClosed.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.PottsCanvasEulerJoin
public import PlanarHom.ColoringEmitterGeometricEuler

/-! Positive Potts foundation from the canvas Euler identity and source reduction. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage

theorem positivePottsFoundation : PositivePottsFoundation :=
  PottsCanvasEulerJoin.positivePottsFoundation_of_euler
    (fun f hf hne=>ColoringEmitter.Canvas.computedGeometricRows_euler f hf hne)

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
