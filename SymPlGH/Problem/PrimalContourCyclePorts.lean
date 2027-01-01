module

public import SymPlGH.Problem.PrimalContourCaps
public import SymPlGH.Problem.Checkerboard.CheckerboardCornerPathTurns
public import SymPlGH.Problem.Checkerboard.CheckerboardRimPortReads

/-!
# The ports of a capped contour as consecutive slots of a cycle

Each slot after the first is an original vertex turn or an
original midpoint of a named interior forest edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardContourRoute

open Equiv Equiv.Perm PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {source : MapCode} {well : source.WellFormed}
variable {used : Set source.CanonicalEdgeDart} {ports : Set (Fin source.dartCount)}
variable {start finish : Fin source.dartCount}
variable (route : CheckerboardContourRoute well (source.rotationPermutation well) used ports start finish)
variable (forest : NamedEdgeForest (source.checkerboardEdgeSource (source.rotationPermutation well))
  (source.checkerboardEdgeTarget (source.rotationPermutation well)) used)
variable (different : source.checkerboardEdgeName well start ≠ source.checkerboardEdgeName well finish)
variable (startFresh : source.checkerboardEdgeName well start ∉ used)
variable (finishFresh : source.checkerboardEdgeName well finish ∉ used)

private abbrev capped := route.primalCappedPath forest different startFresh finishFresh

end SymPlGH.Source.MapCode.CheckerboardContourRoute
