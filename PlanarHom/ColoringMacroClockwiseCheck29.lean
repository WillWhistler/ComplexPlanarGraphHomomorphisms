/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroClockwiseCheck29.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroClockwiseCheck28

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph MultiGraph.Kasteleyn PositiveBlockProgram
set_option maxRecDepth 100000
theorem clockwise_fan_25 : ∀i : Fin 32,ClockwiseRow .fan ⟨800+i.val,by change 800+i.val<1054; omega⟩ := by decide +kernel

theorem clockwise_fan_26 : ∀i : Fin 32,ClockwiseRow .fan ⟨832+i.val,by change 832+i.val<1054; omega⟩ := by decide +kernel

theorem clockwise_fan_27 : ∀i : Fin 32,ClockwiseRow .fan ⟨864+i.val,by change 864+i.val<1054; omega⟩ := by decide +kernel

theorem clockwise_fan_28 : ∀i : Fin 32,ClockwiseRow .fan ⟨896+i.val,by change 896+i.val<1054; omega⟩ := by decide +kernel

end PlanarHom.ColoringEmitter.MacroGeometry
