/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroPointCheckGroup63.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFastEdgeBounds
public import PlanarHom.ColoringMacroPointCheckGroup62

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_11 : ∀i : Fin 64,EdgeInterior .fan ⟨704+i.val,by change 704+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_12 : ∀i : Fin 64,EdgeInterior .fan ⟨768+i.val,by change 768+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_13 : ∀i : Fin 64,EdgeInterior .fan ⟨832+i.val,by change 832+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing
set_option maxRecDepth 100000
 theorem check_fan_EdgeInterior_14 : ∀i : Fin 64,EdgeInterior .fan ⟨896+i.val,by change 896+i.val<2619; omega⟩ := by simp_rw [edgeInterior_eq_fast]; decide +kernel
end PlanarHom.ColoringEmitter.MacroGeometry
