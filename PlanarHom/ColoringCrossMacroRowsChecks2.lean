/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks2.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks1

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem VertexGood_8 : ∀i : Fin 64,VertexGood ⟨512+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_9 : ∀i : Fin 64,VertexGood ⟨576+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_10 : ∀i : Fin 64,VertexGood ⟨640+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_11 : ∀i : Fin 64,VertexGood ⟨704+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
