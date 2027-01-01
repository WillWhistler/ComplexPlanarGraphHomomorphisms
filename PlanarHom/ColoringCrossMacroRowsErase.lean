/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsErase.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRows

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
set_option maxRecDepth 100000

theorem erase_row : ∀v,(row v).map (fun a=>(a.1.val,a.2))=raw v := by decide +kernel

end PlanarHom.ColoringCrossMacroRows
