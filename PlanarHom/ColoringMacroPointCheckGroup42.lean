/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup42.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFastEdgeBounds
public import PlanarHom.ColoringMacroPointCheckGroup41

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_EdgeInterior_11 : ∀i : Fin 64,EdgeInterior .cross ⟨704+i.val,by change 704+i.val<3152; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_EdgeInterior_12 : ∀i : Fin 64,EdgeInterior .cross ⟨768+i.val,by change 768+i.val<3152; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_EdgeInterior_13 : ∀i : Fin 64,EdgeInterior .cross ⟨832+i.val,by change 832+i.val<3152; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_cross_EdgeInterior_14 : ∀i : Fin 64,EdgeInterior .cross ⟨896+i.val,by change 896+i.val<3152; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
