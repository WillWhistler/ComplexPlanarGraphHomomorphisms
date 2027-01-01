module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColouringHardSource
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafFiniteQuery

/-!
# Checked ordinary independent sets as a sharp hard source

The exact source-only private-leaf interpolation converts the already
proved graph three-colouring hard source to the fixed natural NAND
matrix value on checked graph words.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Standard-TM2 nonadaptive sharp hardness of the checked ordinary
independent-set graph-matrix value. -/
def OrdinaryISSharpPComplete : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredFiniteQuery
      bitstringEncoding bitEncoding
      natBitEncoding natBitEncoding
      problem.count ordinaryIS)

/-- Counting independent sets of graphs is #P-complete. -/
theorem ordinary_is_sharp_p_complete : OrdinaryISSharpPComplete := by
  intro problem
  obtain ⟨initial⟩ := three_colouring_graph_structured_sharp_p_hard problem
  exact ⟨threeColourToOrdinaryISStructuredFiniteQuery.comp initial⟩

end SymPlGH.Problem.GraphMatrix
