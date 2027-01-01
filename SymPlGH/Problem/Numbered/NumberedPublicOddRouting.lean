module

public import SymPlGH.Problem.Public.PublicMixedIncidence
public import SymPlGH.Problem.Bipartite.BipartiteCompilerContext
public import SymPlGH.Source.Numeric.NumericOddBoundaryRowsExact
public import SymPlGH.Source.Numeric.NumericOddInitialTablesProgram
public import SymPlGH.Source.Numeric.NumericChordSwitchRoutingProgram
public import PlanarHom.LocalProductRecode
public import PlanarHom.LocalListRecode

/-!
# Costed public input to numbered odd curve routing

The public edge and incidence writers supply the flags, local port rows
and clock. Both printed ends of an original loop keep their own numbers.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.GHStatement (publicComputedRows publicComputedRowsProgram publicEdges_fp)
open PlanarHom.MultiGraph.IncidenceOrdering
open PlanarHom.Complexity

private abbrev N := natBitEncoding
private abbrev NN := prodBitEncoding N N
private abbrev Edges := listBitEncoding NN
private abbrev Rows := numericIncidenceRowsBits
private abbrev Input := prodBitEncoding Edges Rows
private abbrev Public := SymPlGH.GHStatement.publicInputBits.toFinEncoding

end PlanarCounting.Statement
