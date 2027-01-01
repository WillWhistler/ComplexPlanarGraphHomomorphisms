/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup56.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroPointCheckGroup55

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_InteriorOrPort_0 : ∀i : Fin 64,InteriorOrPort .fan ⟨0+i.val,by change 0+i.val<1054; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_InteriorOrPort_1 : ∀i : Fin 64,InteriorOrPort .fan ⟨64+i.val,by change 64+i.val<1054; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_InteriorOrPort_2 : ∀i : Fin 64,InteriorOrPort .fan ⟨128+i.val,by change 128+i.val<1054; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_InteriorOrPort_3 : ∀i : Fin 64,InteriorOrPort .fan ⟨192+i.val,by change 192+i.val<1054; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
