/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup62.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFastEdgeBounds
public import PlanarHom.ColoringMacroPointCheckGroup61

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_7 : ∀i : Fin 64,EdgeInterior .fan ⟨448+i.val,by change 448+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_8 : ∀i : Fin 64,EdgeInterior .fan ⟨512+i.val,by change 512+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_9 : ∀i : Fin 64,EdgeInterior .fan ⟨576+i.val,by change 576+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_10 : ∀i : Fin 64,EdgeInterior .fan ⟨640+i.val,by change 640+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
