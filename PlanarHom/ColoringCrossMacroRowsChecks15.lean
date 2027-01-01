/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks15.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks14

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_40 : ∀i : Fin 64,DartGood ⟨2560+i.val,by omega⟩ := by decide +kernel

theorem DartGood_41 : ∀i : Fin 64,DartGood ⟨2624+i.val,by omega⟩ := by decide +kernel

theorem DartGood_42 : ∀i : Fin 64,DartGood ⟨2688+i.val,by omega⟩ := by decide +kernel

theorem DartGood_43 : ∀i : Fin 64,DartGood ⟨2752+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
