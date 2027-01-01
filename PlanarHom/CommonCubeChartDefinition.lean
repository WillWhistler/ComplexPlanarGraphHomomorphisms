/-
Adapted from `planar-homomorphisms-lean/PlanarHom/CommonCubeChartDefinition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ClosedFamilyTensor

/-! A common cube chart records a maximal matrix, its positive logarithmic
support, and a graph isomorphism with a Boolean cube. -/

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators
namespace PlanarHom.ClosedMatrixFamily
open LogarithmicSupport Boolean CubeTensorExponential
variable {q : ℕ}
structure CommonCubeChart (S : Set (Matrix (Fin q) (Fin q) ℝ)) where
  dimension : ℕ
  maximum : Matrix (Fin q) (Fin q) ℝ
  admissible : Admissible S maximum
  isMaximum : IsMaximum S maximum
  positive_log : ∀ i j,(logSupport maximum).Adj i j→0<EntropyCompletion.matrixLog maximum i j
  graphIso : logSupport maximum ≃g cubeGraph dimension
end PlanarHom.ClosedMatrixFamily
