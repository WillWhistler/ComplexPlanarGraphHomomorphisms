module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleFieldedProgram
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleExpansion
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomFieldMap
public import SymPlGH.Problem.TwoSorted.TwoSortedSelectedRowProjection
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedSwap
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Costed original-palette query for the marked root bundle

The local two-centre interaction is defined in the original exact
field from the supplied block and an actual unary mark. Summing its
private colours gives an exact GH graph value. The source-paid marked
fielded compiler is a one-query reduction with identity answer
recovery, including loops, parallel edges and source isolates.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators
open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity

private noncomputable abbrev FieldBits (P : ExactFieldPresentation) :=
  (numberFieldEncoding P.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted
