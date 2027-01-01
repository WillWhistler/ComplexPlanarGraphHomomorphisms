/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks14.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks13

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_36 : ∀i : Fin 64,DartGood ⟨2304+i.val,by omega⟩ := by decide +kernel

theorem DartGood_37 : ∀i : Fin 64,DartGood ⟨2368+i.val,by omega⟩ := by decide +kernel

theorem DartGood_38 : ∀i : Fin 64,DartGood ⟨2432+i.val,by omega⟩ := by decide +kernel

theorem DartGood_39 : ∀i : Fin 64,DartGood ⟨2496+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
