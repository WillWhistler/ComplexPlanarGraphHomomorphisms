/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks3.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks2

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem VertexGood_12 : ∀i : Fin 64,VertexGood ⟨768+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_13 : ∀i : Fin 64,VertexGood ⟨832+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_14 : ∀i : Fin 64,VertexGood ⟨896+i.val,by omega⟩ := by decide +kernel

theorem VertexGood_15 : ∀i : Fin 64,VertexGood ⟨960+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
