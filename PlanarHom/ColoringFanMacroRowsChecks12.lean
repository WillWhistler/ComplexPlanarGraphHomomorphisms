/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringFanMacroRowsChecks12.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringFanMacroRowsChecks11

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringFanMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_31 : ∀i : Fin 64,DartGood ⟨1984+i.val,by omega⟩ := by decide +kernel

theorem DartGood_32 : ∀i : Fin 64,DartGood ⟨2048+i.val,by omega⟩ := by decide +kernel

theorem DartGood_33 : ∀i : Fin 64,DartGood ⟨2112+i.val,by omega⟩ := by decide +kernel

theorem DartGood_34 : ∀i : Fin 64,DartGood ⟨2176+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringFanMacroRows
