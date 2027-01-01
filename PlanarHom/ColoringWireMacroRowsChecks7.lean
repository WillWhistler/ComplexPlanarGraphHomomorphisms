/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringWireMacroRowsChecks7.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringWireMacroRowsChecks6

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringWireMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_19 : ∀i : Fin 64,DartGood ⟨1216+i.val,by omega⟩ := by decide +kernel

theorem DartGood_20 : ∀i : Fin 33,DartGood ⟨1280+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringWireMacroRows
