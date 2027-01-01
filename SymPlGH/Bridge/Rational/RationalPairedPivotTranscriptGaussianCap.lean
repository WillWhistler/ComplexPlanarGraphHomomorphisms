module

public import SymPlGH.Bridge.Rational.RationalPivotTranscriptFold
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedFold
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptStep
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryOuterCap

/-!
# Gaussian size inside the paired physical transcript

The paired row-list machine leaves the Gaussian and printed-column
fold unchanged. The checked minor-history bit bound therefore pays
for its Gaussian component on every in-range augmented prefix. This
bridge does not infer any bound on the additional row lists.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev QLL :=
  listBitEncoding (listBitEncoding ratBitEncoding)
private abbrev Gaussian := prodBitEncoding natBitEncoding QLL

end SymPlGH.Bridge
