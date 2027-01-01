/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroClockwiseCheck6.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroClockwiseCheck5

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph MultiGraph.Kasteleyn PositiveBlockProgram
set_option maxRecDepth 100000
theorem clockwise_wireBottom_7 : ∀i : Fin 32,ClockwiseRow .wireBottom ⟨224+i.val,by change 224+i.val<530; omega⟩ := by decide +kernel

theorem clockwise_wireBottom_8 : ∀i : Fin 32,ClockwiseRow .wireBottom ⟨256+i.val,by change 256+i.val<530; omega⟩ := by decide +kernel

theorem clockwise_wireBottom_9 : ∀i : Fin 32,ClockwiseRow .wireBottom ⟨288+i.val,by change 288+i.val<530; omega⟩ := by decide +kernel

theorem clockwise_wireBottom_10 : ∀i : Fin 32,ClockwiseRow .wireBottom ⟨320+i.val,by change 320+i.val<530; omega⟩ := by decide +kernel

end PlanarHom.ColoringEmitter.MacroGeometry
