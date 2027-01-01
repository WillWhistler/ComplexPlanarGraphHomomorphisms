/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringTestMacroRowsChecks1.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringTestMacroRowsChecks0

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringTestMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
set_option maxRecDepth 100000
theorem DartGood_2 : ∀i : Fin 64,DartGood ⟨128+i.val,by omega⟩ := by decide +kernel

theorem DartGood_3 : ∀i : Fin 64,DartGood ⟨192+i.val,by omega⟩ := by decide +kernel

theorem DartGood_4 : ∀i : Fin 16,DartGood ⟨256+i.val,by omega⟩ := by decide +kernel

end PlanarHom.ColoringTestMacroRows
