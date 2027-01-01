/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsChecks17.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRowsChecks16

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_48 : ∀i : Fin 64,DartGood ⟨3072+i.val,by omega⟩ := by decide +kernel

theorem DartGood_49 : ∀i : Fin 16,DartGood ⟨3136+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
