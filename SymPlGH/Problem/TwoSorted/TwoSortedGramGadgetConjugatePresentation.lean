module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomFieldMap
public import SymPlGH.Statement.FiniteQbarPresentation
public import SymPlGH.Statement.QbarComplexEmbedding

/-!
# One exact presentation for a rectangular table and its conjugate

A finite algebraic complex table and its entrywise complex conjugate
admit one rational-coordinate number-field presentation. The two
tables become the fixed signatures of the ordered binary palette.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical ComplexConjugate
open SymPlGH.Statement

private theorem star_isAlgebraic (z : ℂ)
    (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (star z) := by
  simpa [Complex.conjAe] using
    hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

end SymPlGH.TwoSorted
