/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroClockwisePredicates.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringEmitterMacroRows
public import PlanarHom.ColoringMacroIntegerRays

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph MultiGraph.Kasteleyn PositiveBlockProgram

def ClockwiseRow (s : CellShape) (v : LocalPatch.NumericVertex s) : Prop :=
  ((MacroRows.numericRows s).row v).Pairwise (fun a b=>IntegerClockwise (integerRay s a) (integerRay s b))
instance (s : CellShape) (v : LocalPatch.NumericVertex s) : Decidable (ClockwiseRow s v) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

end PlanarHom.ColoringEmitter.MacroGeometry
