/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup30.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroPointCheckGroup29

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_PointBound_3 : ∀i : Fin 64,PointBound .cross ⟨192+i.val,by change 192+i.val<1270; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_PointBound_4 : ∀i : Fin 64,PointBound .cross ⟨256+i.val,by change 256+i.val<1270; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_PointBound_5 : ∀i : Fin 64,PointBound .cross ⟨320+i.val,by change 320+i.val<1270; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_PointBound_6 : ∀i : Fin 64,PointBound .cross ⟨384+i.val,by change 384+i.val<1270; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
