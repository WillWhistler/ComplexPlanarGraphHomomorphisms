module

public import SymPlGH.Problem.AllBicycleDimensionProgram
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed cardinality of the public GH bicycle space

The bicycle-space dimension never exceeds the unary vertex count.
The physical Laplacian rows provide one frame per vertex; taking the
dimension-length prefix pays for every output bit of its power of two.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

private abbrev Public := publicInputBits.toFinEncoding
private abbrev N := SymPlGH.natBitEncoding
private abbrev Row := SymPlGH.listBitEncoding
  SymPlGH.boolBitEncoding

end
end SymPlGH.GHStatement
