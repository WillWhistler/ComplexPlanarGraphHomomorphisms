/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup4.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroPointCheckGroup3

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_InteriorOrPort_7 : ∀i : Fin 64,InteriorOrPort .wireTop ⟨448+i.val,by change 448+i.val<530; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_InteriorOrPort_8 : ∀i : Fin 18,InteriorOrPort .wireTop ⟨512+i.val,by change 512+i.val<530; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_EdgeInterior_0 : ∀i : Fin 64,EdgeInterior .wireTop ⟨0+i.val,by change 0+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_EdgeInterior_1 : ∀i : Fin 64,EdgeInterior .wireTop ⟨64+i.val,by change 64+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
