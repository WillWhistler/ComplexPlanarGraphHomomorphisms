/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringFanMacroRowsChecks14.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringFanMacroRowsChecks13

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringFanMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_39 : ∀i : Fin 64,DartGood ⟨2496+i.val,by omega⟩ := by decide +kernel

theorem DartGood_40 : ∀i : Fin 59,DartGood ⟨2560+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringFanMacroRows
