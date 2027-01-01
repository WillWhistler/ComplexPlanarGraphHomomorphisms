/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroClockwiseCheck30.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroClockwiseCheck29

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph MultiGraph.Kasteleyn PositiveBlockProgram
set_option maxRecDepth 100000
theorem clockwise_fan_29 : ∀i : Fin 32,ClockwiseRow .fan ⟨928+i.val,by change 928+i.val<1054; omega⟩ := by decide +kernel

theorem clockwise_fan_30 : ∀i : Fin 32,ClockwiseRow .fan ⟨960+i.val,by change 960+i.val<1054; omega⟩ := by decide +kernel

theorem clockwise_fan_31 : ∀i : Fin 32,ClockwiseRow .fan ⟨992+i.val,by change 992+i.val<1054; omega⟩ := by decide +kernel

theorem clockwise_fan_32 : ∀i : Fin 30,ClockwiseRow .fan ⟨1024+i.val,by change 1024+i.val<1054; omega⟩ := by decide +kernel

end PlanarHom.ColoringEmitter.MacroGeometry
