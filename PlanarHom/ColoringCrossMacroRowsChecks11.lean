/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks11.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks10

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_24 : ∀i : Fin 64,DartGood ⟨1536+i.val,by omega⟩ := by decide +kernel

theorem DartGood_25 : ∀i : Fin 64,DartGood ⟨1600+i.val,by omega⟩ := by decide +kernel

theorem DartGood_26 : ∀i : Fin 64,DartGood ⟨1664+i.val,by omega⟩ := by decide +kernel

theorem DartGood_27 : ∀i : Fin 64,DartGood ⟨1728+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
