/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks0.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsPredicates

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem VertexGood_0 : ∀i : Fin 64,VertexGood ⟨0+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_1 : ∀i : Fin 64,VertexGood ⟨64+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_2 : ∀i : Fin 64,VertexGood ⟨128+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_3 : ∀i : Fin 64,VertexGood ⟨192+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
