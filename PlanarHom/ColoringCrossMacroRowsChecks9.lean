/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks9.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks8

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_16 : ∀i : Fin 64,DartGood ⟨1024+i.val,by omega⟩ := by decide +kernel

theorem DartGood_17 : ∀i : Fin 64,DartGood ⟨1088+i.val,by omega⟩ := by decide +kernel

theorem DartGood_18 : ∀i : Fin 64,DartGood ⟨1152+i.val,by omega⟩ := by decide +kernel

theorem DartGood_19 : ∀i : Fin 64,DartGood ⟨1216+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
