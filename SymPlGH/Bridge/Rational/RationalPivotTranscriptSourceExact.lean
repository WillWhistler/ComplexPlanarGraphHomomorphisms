module

public import SymPlGH.Bridge.Rational.RationalPivotTranscriptFold
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryOuterCap
public import SymPlGH.Complexity.Structured.RationalMatrixPivotTranscriptSourceFold

/-!
# Exact source-paid Gaussian output with printed pivot columns

The transcript is an ordered sublist of the physical column schedule,
so its encoded size is paid for by the complete source word. Combining
this with the quartic Gaussian matrix-state cap gives an
all-prefix cap for the actual transcript machine on augmented rational
matrices. The Gaussian projection agrees with the Gaussian fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev QL := listBitEncoding ratBitEncoding
private abbrev QLL := listBitEncoding QL
private abbrev N := natBitEncoding
private abbrev NL := listBitEncoding N
private abbrev GaussianState := prodBitEncoding N QLL
private abbrev TranscriptState := prodBitEncoding GaussianState NL
private abbrev Source := inputEncoding GaussianState N

end SymPlGH.Bridge
