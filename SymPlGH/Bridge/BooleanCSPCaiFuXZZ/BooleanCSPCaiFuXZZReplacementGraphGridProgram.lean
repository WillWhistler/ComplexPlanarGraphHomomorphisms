module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZReplacementNumericProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-! Source-paid ordered public query-word list for an already framed
grid of XZZ cap marker pairs. Each row retains the identical endpoint-
only source graph and prints its own capped replacement graph. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

private abbrev Markers := SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
private abbrev Caps := SymPlGH.prodBitEncoding Markers Markers
private noncomputable abbrev Source :=
  caiFuXZZCubicBipartitePlaneSourceBitEncoding
private noncomputable abbrev Public := PlanarCounting.Statement.publicGraphBits

end SymPlGH.Bridge
