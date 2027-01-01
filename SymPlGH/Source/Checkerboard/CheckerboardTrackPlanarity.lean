module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackFaceCorners
public import SymPlGH.Source.Checkerboard.CheckerboardTrackComponents
public import SymPlGH.Bridge.RotationContourEulerSystem

/-!
# Plane realizations of the original track carrier

The track rotation has one corner walk per original dart and
retains the original connected components. Its Euler measure
equals the original map's measure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization

variable {code : MapCode} (well : code.WellFormed)

local instance (code : MapCode) : Finite code.CanonicalEdgeDart :=
  Finite.of_injective (fun e : code.CanonicalEdgeDart => e.val) Subtype.val_injective

end SymPlGH.Source.MapCode
