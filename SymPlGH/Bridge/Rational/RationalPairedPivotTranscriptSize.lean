module

public import SymPlGH.Bridge.Rational.RationalSelectedRowTranscriptSize
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptStep

/-!
# Quartic bit cap for the paired Gaussian transcript

The paired physical state carries the Gaussian matrix and pivot rank,
printed pivot columns, the current permutation of source-row labels,
and printed selected source rows. A quartic cap for the Gaussian state,
a source-word cap for selected columns and the quadratic row-state
bound yield one quartic cap for the complete encoded state.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

private abbrev QLL := listBitEncoding (listBitEncoding ratBitEncoding)
private abbrev NL := listBitEncoding natBitEncoding
private abbrev Gaussian := prodBitEncoding natBitEncoding QLL
private abbrev ColumnState := prodBitEncoding Gaussian NL
private abbrev RowState := prodBitEncoding NL NL

end SymPlGH.Bridge
