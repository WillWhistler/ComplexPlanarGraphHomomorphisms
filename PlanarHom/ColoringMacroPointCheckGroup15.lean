/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup15.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroPointCheckGroup14

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireBottom_EdgeInterior_3 : ∀i : Fin 64,EdgeInterior .wireBottom ⟨192+i.val,by change 192+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireBottom_EdgeInterior_4 : ∀i : Fin 64,EdgeInterior .wireBottom ⟨256+i.val,by change 256+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireBottom_EdgeInterior_5 : ∀i : Fin 64,EdgeInterior .wireBottom ⟨320+i.val,by change 320+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireBottom_EdgeInterior_6 : ∀i : Fin 64,EdgeInterior .wireBottom ⟨384+i.val,by change 384+i.val<1313; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
