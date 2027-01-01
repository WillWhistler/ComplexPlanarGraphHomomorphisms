/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringFanMacroRowsChecks5.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringFanMacroRowsChecks4

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringFanMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_3 : ∀i : Fin 64,DartGood ⟨192+i.val,by omega⟩ := by decide +kernel

theorem DartGood_4 : ∀i : Fin 64,DartGood ⟨256+i.val,by omega⟩ := by decide +kernel

theorem DartGood_5 : ∀i : Fin 64,DartGood ⟨320+i.val,by omega⟩ := by decide +kernel

theorem DartGood_6 : ∀i : Fin 64,DartGood ⟨384+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringFanMacroRows
