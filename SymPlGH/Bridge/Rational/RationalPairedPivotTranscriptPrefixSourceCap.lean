module

public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptHistoryFold
public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptSourceCap
public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptGaussianCap

/-!
# One physical paired-prefix source cap

The paired history identifies the printed row lists. Column
projection supplies the rank, printed-column sublist and Gaussian
matrix bound. Together these discharge the cap on one ordinary
prefix of an augmented rational source word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev QLL :=
  listBitEncoding (listBitEncoding ratBitEncoding)
private abbrev N := natBitEncoding
private abbrev NL := listBitEncoding N
private abbrev Gaussian := prodBitEncoding N QLL
private abbrev ColumnState := prodBitEncoding Gaussian NL
private abbrev RowState := prodBitEncoding NL NL
private abbrev State := prodBitEncoding ColumnState RowState
private abbrev Source := inputEncoding State N


end SymPlGH.Bridge
