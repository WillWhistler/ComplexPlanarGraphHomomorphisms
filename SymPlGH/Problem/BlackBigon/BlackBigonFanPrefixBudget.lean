module

public import SymPlGH.Problem.BlackBigon.BlackBigonFanWrittenBound
public import SymPlGH.Problem.BlackBigon.BlackBigonFanBudgetProgram

/-!
# A unary allowance for a measured chronological fan

The input contains the literal starting state, the visit tape and
its physical arms. Every prefix is bounded by a polynomial in
these sizes, independent of the expanded words they denote.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding
private abbrev State := blackBigonStackFanOuterStateBits
private abbrev Clock := prodBitEncoding fieldedCheckerboardStepBits (prodBitEncoding rootRosterBits N)

attribute [local irreducible] blackBigonStackFanOuterStepProgram blackBigonOneStripFanProgram

end SymPlGH.Record
