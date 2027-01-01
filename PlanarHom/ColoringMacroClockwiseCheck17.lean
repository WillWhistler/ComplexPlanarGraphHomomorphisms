/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroClockwiseCheck17.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroClockwiseCheck16

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph MultiGraph.Kasteleyn PositiveBlockProgram
set_option maxRecDepth 100000
theorem clockwise_cross_17 : ∀i : Fin 32,ClockwiseRow .cross ⟨544+i.val,by change 544+i.val<1270; omega⟩ := by decide +kernel

theorem clockwise_cross_18 : ∀i : Fin 32,ClockwiseRow .cross ⟨576+i.val,by change 576+i.val<1270; omega⟩ := by decide +kernel

theorem clockwise_cross_19 : ∀i : Fin 32,ClockwiseRow .cross ⟨608+i.val,by change 608+i.val<1270; omega⟩ := by decide +kernel

theorem clockwise_cross_20 : ∀i : Fin 32,ClockwiseRow .cross ⟨640+i.val,by change 640+i.val<1270; omega⟩ := by decide +kernel

end PlanarHom.ColoringEmitter.MacroGeometry
