/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup70.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFastEdgeBounds
public import PlanarHom.ColoringMacroPointCheckGroup69

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_39 : ∀i : Fin 64,EdgeInterior .fan ⟨2496+i.val,by change 2496+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_40 : ∀i : Fin 59,EdgeInterior .fan ⟨2560+i.val,by change 2560+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_test_PointBound_0 : ∀i : Fin 64,PointBound .test ⟨0+i.val,by change 0+i.val<114; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_test_PointBound_1 : ∀i : Fin 50,PointBound .test ⟨64+i.val,by change 64+i.val<114; omega⟩ := by decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
