module

public import SymPlGH.Problem.Public.PublicActivePrintedGraph
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Statement.PlanarCountingEncodingProperties
/-!
# Size of the ordered active public graph

The explicit active printer never creates a new edge occurrence and only
removes vertices. Its public numeric code has a quadratic word bound in the
original unary-vertex public input word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix

/-- Every original edge occurrence survives in the printed public code. -/
@[simp] theorem publicPrintedActiveCode_edges_length
    (input : PlaneGraphInput) :
    (publicPrintedActiveCode input).edges.length =
      input.val.edges.length := by
  simp [publicPrintedActiveCode, printedActiveEdges]

end SymPlGH.GHStatement
