/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks16.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks15

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_44 : ∀i : Fin 64,DartGood ⟨2816+i.val,by omega⟩ := by decide +kernel

theorem DartGood_45 : ∀i : Fin 64,DartGood ⟨2880+i.val,by omega⟩ := by decide +kernel

theorem DartGood_46 : ∀i : Fin 64,DartGood ⟨2944+i.val,by omega⟩ := by decide +kernel

theorem DartGood_47 : ∀i : Fin 64,DartGood ⟨3008+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
