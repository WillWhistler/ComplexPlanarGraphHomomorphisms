module

public import SymPlGH.Problem.BooleanQPresentation
public import SymPlGH.Problem.Public.PublicLaplacianRowsWriter
public import SymPlGH.Algorithm.Pfaffian.BooleanHomogeneousBasisProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanHomogeneousRankCorrect
public import SymPlGH.Complexity.Structured.BooleanClearDiagonalProgram
public import SymPlGH.Problem.BicycleCardinalityProgram
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Exact public evaluation of the four-colour bilinear GH factor

The public graph writer prints mod-two adjacency rows, whose computed
rank gives the exponent in the exact value formula. Vertex frames pay
for both powers of two, and the fixed rational presentation writes the
result in its public coordinate encoding.
-/

@[expose] public section

namespace SymPlGH.BooleanBilinear

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge
open SymPlGH.Statement
open scoped Classical

noncomputable section

private abbrev Public := publicInputBits.toFinEncoding
private abbrev N := SymPlGH.natBitEncoding

end
end SymPlGH.BooleanBilinear
