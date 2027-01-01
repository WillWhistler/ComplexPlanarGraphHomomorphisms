/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringFanMacroRowsChecks11.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringFanMacroRowsChecks10

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringFanMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_27 : ∀i : Fin 64,DartGood ⟨1728+i.val,by omega⟩ := by decide +kernel

theorem DartGood_28 : ∀i : Fin 64,DartGood ⟨1792+i.val,by omega⟩ := by decide +kernel

theorem DartGood_29 : ∀i : Fin 64,DartGood ⟨1856+i.val,by omega⟩ := by decide +kernel

theorem DartGood_30 : ∀i : Fin 64,DartGood ⟨1920+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringFanMacroRows
