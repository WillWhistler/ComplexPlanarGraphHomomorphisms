module

public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptSize
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptCanonicalSource
public import SymPlGH.Complexity.Structured.RationalMatrixMemberSize
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryBitBound
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryInactiveBound
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows

/-!
# Source-relative cap for a paired Gaussian prefix

A pivot-minor history supplies the mathematical row labels and
selected source rows at one prefix. The physical selected-column
transcript is a sublist of the consumed source schedule. Combined
with the Gaussian quartic entry cap, these facts bound the
complete paired state by the cap printed from the canonical source
word. The theorem is local to a prefix; the ordinary fold invariant
must supply its hypotheses for every prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Core

private abbrev QLL := listBitEncoding (listBitEncoding ratBitEncoding)
private abbrev NL := listBitEncoding natBitEncoding
private abbrev Gaussian := prodBitEncoding natBitEncoding QLL
private abbrev ColumnState := prodBitEncoding Gaussian NL
private abbrev RowState := prodBitEncoding NL NL
private abbrev State := prodBitEncoding ColumnState RowState
private abbrev Source := inputEncoding State natBitEncoding

end SymPlGH.Bridge
