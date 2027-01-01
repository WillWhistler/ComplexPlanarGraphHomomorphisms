module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedMarks
public import SymPlGH.Problem.Projected.ProjectedDegreeTwoProductFork
public import SymPlGH.Problem.Projected.ProjectedHostRootSubstitution

/-!
# Cut the resolved black bigon at two bare original flags

The order of the two printed controls selects the cyclic arcs.
Each arc contains the whole product factors at its positions,
including any paid strip whose subtree lies on that arc.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The leaf of a bare original flag. -/
def bareProjectedHostFlag (mark : LiveHostProjectorMark) (hints : List Unit) : ProjectedHostTree :=
  .leaf (some (.inr mark)) hints

/-- A cut of the actual product factors through two bare flags.
Every factor on either arc is kept whole. -/
structure BlackBigonProjectedFactorCut (tree : ProjectedHostTree)
    (marks : LiveHostProjectorMark × LiveHostProjectorMark) where
  forward : Bool
  before : List ProjectedHostTree
  between : List ProjectedHostTree
  after : List ProjectedHostTree
  firstHints : List Unit
  lastHints : List Unit
  factors : projectedHostFactors tree =
    before ++ bareProjectedHostFlag (if forward then marks.1 else marks.2) firstHints ::
      (between ++ bareProjectedHostFlag (if forward then marks.2 else marks.1) lastHints :: after)

namespace BlackBigonProjectedFactorCut

variable {tree : ProjectedHostTree} {marks : LiveHostProjectorMark × LiveHostProjectorMark}

/-- The first arc starts at the first printed flag, even when
that label occurs later in the placed postorder. -/
def firstArc (cut : BlackBigonProjectedFactorCut tree marks) : List ProjectedHostTree :=
  if cut.forward then cut.between else cut.after ++ cut.before

/-- The last arc of the cut. -/
def lastArc (cut : BlackBigonProjectedFactorCut tree marks) : List ProjectedHostTree :=
  if cut.forward then cut.after ++ cut.before else cut.between

end BlackBigonProjectedFactorCut

end SymPlGH.Record
