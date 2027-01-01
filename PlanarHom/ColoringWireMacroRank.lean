/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringWireMacroRank.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringWireMacroSpatialData

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringWireMacroCoordinates
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem rank_point : ∀ v,coordinateRank (point v)=v := by
  intro v
  fin_cases v <;> rfl
end PlanarHom.ColoringWireMacroCoordinates
