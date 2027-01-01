module

public import SymPlGH.Problem.Twin.TwinSplitLoopDegrees
/-!
# Incidence contraction for physical twin packages

The local path, `N₀` edges and original-matrix loops are placed at every
edge end. A class pin at each end represents the class propagated by the
`1_tw` edges at its original vertex. This module sums all internal colours
and obtains the value of the moment-gauged quotient on an arbitrary finite
multigraph. The pins are an algebraic intermediate interface; a graph
construction must realize their equality constraints with actual edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- The original endpoint of an edge occurrence, with `false` for the
source end and `true` for the destination end. A loop has two ends. -/
def endVertex {V E : Type} (G : MultiGraph V E)
    (endPoint : E × Bool) : V :=
  if endPoint.2 then G.dst endPoint.1 else G.src endPoint.1

end SymPlGH.GHStatement
