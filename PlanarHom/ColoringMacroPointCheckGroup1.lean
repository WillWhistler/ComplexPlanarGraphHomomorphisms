/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup1.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroPointCheckGroup0

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_PointBound_4 : ∀i : Fin 64,PointBound .wireTop ⟨256+i.val,by change 256+i.val<530; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_PointBound_5 : ∀i : Fin 64,PointBound .wireTop ⟨320+i.val,by change 320+i.val<530; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_PointBound_6 : ∀i : Fin 64,PointBound .wireTop ⟨384+i.val,by change 384+i.val<530; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireTop_PointBound_7 : ∀i : Fin 64,PointBound .wireTop ⟨448+i.val,by change 448+i.val<530; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
