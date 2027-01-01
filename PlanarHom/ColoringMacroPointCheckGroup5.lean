/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup5.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroPointCheckGroup4

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_EdgeInterior_2 : ∀i : Fin 64,EdgeInterior .wireTop ⟨128+i.val,by change 128+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_EdgeInterior_3 : ∀i : Fin 64,EdgeInterior .wireTop ⟨192+i.val,by change 192+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_EdgeInterior_4 : ∀i : Fin 64,EdgeInterior .wireTop ⟨256+i.val,by change 256+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_EdgeInterior_5 : ∀i : Fin 64,EdgeInterior .wireTop ⟨320+i.val,by change 320+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
