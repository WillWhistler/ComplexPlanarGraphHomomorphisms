module

public import SymPlGH.Problem.ConnectedBicycleDimensionProgram
public import SymPlGH.Problem.Public.PublicComponentCountProgram

/-!
# Bicycle dimension on arbitrary public GH graphs

The checked vertex count, endpoint-component count, and mod-two Laplacian
rank are combined by binary natural arithmetic. The dimension formula
holds for empty and disconnected graphs as well as connected ones.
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

end
end SymPlGH.GHStatement
