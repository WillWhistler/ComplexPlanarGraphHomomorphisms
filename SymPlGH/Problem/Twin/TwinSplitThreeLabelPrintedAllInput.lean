module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPublicGHCodeProgram
public import SymPlGH.Problem.ActivePublicInput
public import SymPlGH.Problem.Twin.TwinSplitNumberedGraph
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.MixedEvaluationSemantics
public import PlanarHom.MixedEvaluationProblem
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import PlanarHom.MixedPlanarCode
/-!
# Three-resource twin splitting after the source-paid active printer

The source graph is first compacted by an actual polynomial-time public
plane-graph program. The physical three-resource query is then formed on
that printed graph. Its incidence ordering and expansion writer remain
separate construction obligations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open Classical

/-- The source-paid public graph writer retains the original number of
edge occurrences. -/
@[simp] theorem publicPrintedActivePlaneInputProgram_edges_length
    (input : PlaneGraphInput) :
    (publicPrintedActivePlaneInputProgram.run input).val.edges.length =
      input.val.edges.length := by
  rw [publicPrintedActivePlaneInputProgram_run]
  exact publicPrintedActiveCode_edges_length input

end SymPlGH.GHStatement
