/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks6.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks5

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_4 : ∀i : Fin 64,DartGood ⟨256+i.val,by omega⟩ := by decide +kernel

theorem DartGood_5 : ∀i : Fin 64,DartGood ⟨320+i.val,by omega⟩ := by decide +kernel

theorem DartGood_6 : ∀i : Fin 64,DartGood ⟨384+i.val,by omega⟩ := by decide +kernel

theorem DartGood_7 : ∀i : Fin 64,DartGood ⟨448+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
