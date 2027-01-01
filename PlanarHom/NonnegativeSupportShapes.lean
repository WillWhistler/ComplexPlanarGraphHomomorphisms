/-
Adapted from `planar-homomorphisms-lean/PlanarHom/NonnegativeSupportShapes.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.NonnegativeSupportShapesBasic
public import PlanarHom.NonbasicSupportHardness

@[expose] public section

noncomputable section
open Classical
set_option autoImplicit false
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open Complexity RootedRestriction NonnegativeSupportShapes
variable {q : ℕ}

theorem nonnegative_support_shapes_of_not_hard (hPotts : PositivePottsFoundation)
    (L : RealLanguage q 1 0) (hs : ∀ i j,L.matrices 0 i j=L.matrices 0 j i)
    (hnn : ∀ i j,0≤L.matrices 0 i j) (hw : ∀ i,0<L.weights i)
    (hnot : ¬PromisedSharpPHard L.problem) :
    ∀ c : (colorSupport (L.matrices 0) hs).ConnectedComponent,
      Shape (fun i j : c.supp=>L.matrices 0 i.val j.val) := by
  have hb := L.numerical_support_basic_of_not_hard hPotts hs hw hnot
  intro c
  exact shape_of_basic_support _ (fun i j=>hs _ _) (fun i j=>hnn _ _) (hb c)

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
