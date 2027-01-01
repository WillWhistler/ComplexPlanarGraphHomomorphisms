/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup26.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFastEdgeBounds
public import PlanarHom.ColoringMacroPointCheckGroup25

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireDown_EdgeInterior_8 : ∀i : Fin 64,EdgeInterior .wireDown ⟨512+i.val,by change 512+i.val<1313; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireDown_EdgeInterior_9 : ∀i : Fin 64,EdgeInterior .wireDown ⟨576+i.val,by change 576+i.val<1313; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireDown_EdgeInterior_10 : ∀i : Fin 64,EdgeInterior .wireDown ⟨640+i.val,by change 640+i.val<1313; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_wireDown_EdgeInterior_11 : ∀i : Fin 64,EdgeInterior .wireDown ⟨704+i.val,by change 704+i.val<1313; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
