module

public import SymPlGH.Problem.Components
public import SymPlGH.Problem.BicycleRankRows
public import PlanarHom.PottsComponentCode
public import PlanarHom.ColoringIncidenceComponents
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Costed public GH component count

The checked source component writer emits one framed code per endpoint
component. A physical list-length scan returns their number in binary.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

private abbrev Public := publicInputBits.toFinEncoding
private abbrev N := SymPlGH.natBitEncoding

end
end SymPlGH.GHStatement
