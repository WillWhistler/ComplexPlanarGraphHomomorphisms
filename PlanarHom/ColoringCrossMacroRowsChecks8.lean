/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks8.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks7

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_12 : ∀i : Fin 64,DartGood ⟨768+i.val,by omega⟩ := by decide +kernel

theorem DartGood_13 : ∀i : Fin 64,DartGood ⟨832+i.val,by omega⟩ := by decide +kernel

theorem DartGood_14 : ∀i : Fin 64,DartGood ⟨896+i.val,by omega⟩ := by decide +kernel

theorem DartGood_15 : ∀i : Fin 64,DartGood ⟨960+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
