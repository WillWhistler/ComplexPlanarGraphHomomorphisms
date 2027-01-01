module

public import SymPlGH.Source.Numeric.NumericOddInitialColumnsProgram
public import SymPlGH.Source.Numeric.NumericChordSwitchCandidateProgram

/-!
# Initial printed tables from original incidence and edge words

The original edge frames and printed odd row indices pay for all flag
frames. The output uses the same port lists and mate columns as the
bounded chord switch.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev U := unitBitEncoding
private abbrev LN := listBitEncoding N
private abbrev LLN := listBitEncoding LN
private abbrev Rows := numericIncidenceRowsBits

end SymPlGH.Source
