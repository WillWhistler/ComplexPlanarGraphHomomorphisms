/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks7.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks6

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_8 : ∀i : Fin 64,DartGood ⟨512+i.val,by omega⟩ := by decide +kernel

theorem DartGood_9 : ∀i : Fin 64,DartGood ⟨576+i.val,by omega⟩ := by decide +kernel

theorem DartGood_10 : ∀i : Fin 64,DartGood ⟨640+i.val,by omega⟩ := by decide +kernel

theorem DartGood_11 : ∀i : Fin 64,DartGood ⟨704+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
