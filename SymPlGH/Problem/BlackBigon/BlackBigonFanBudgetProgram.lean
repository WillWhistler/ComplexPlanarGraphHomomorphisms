module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# A unary allowance for a measured chronological fan

The input contains the literal starting state, the visit tape and
its physical arms. Every prefix is bounded by a polynomial in
these sizes, independent of the expanded words they denote.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev State_blackBigonFanBudgetProgram := blackBigonStackFanOuterStateBits
abbrev BlackBigonFanBudgetProgram.Commands := listBitEncoding blackBigonStackFanCommandBits
open BlackBigonFanBudgetProgram
abbrev BlackBigonFanBudgetProgram.Fan := listBitEncoding physicalRootPortBits
abbrev BlackBigonFanBudgetProgram.Frame := prodBitEncoding State_blackBigonFanBudgetProgram (prodBitEncoding Commands Fan)

/-- The input of the fan budget program. -/
abbrev BlackBigonFanBudgetInput := BlackBigonStackFanOuterState × (List BlackBigonStackFanCommand × List DecoratedRootSlot)
/-- The bit encoding of `BlackBigonFanBudgetInput`. -/
abbrev blackBigonFanBudgetInputBits : BitEncoding BlackBigonFanBudgetInput := Frame

/-- The current encoded state and two finite visit counts set the
allowance. All three numbers are computed by unary length readers. -/
def blackBigonFanBudgetProgram : Program BlackBigonFanBudgetInput ℕ Frame unaryNatBitEncoding := by
  let state := projectFirst State_blackBigonFanBudgetProgram (prodBitEncoding Commands Fan)
  let tasks := projectSecond State_blackBigonFanBudgetProgram (prodBitEncoding Commands Fan)
  let visits := (framedListLengthUnary blackBigonStackFanCommandBits).comp ((projectFirst Commands Fan).comp tasks)
  let arms := (framedListLengthUnary physicalRootPortBits).comp ((projectSecond Commands Fan).comp tasks)
  let grow := successorUnary.comp (addUnary.comp (arms.fanout arms))
  let cost := mulUnary.comp (visits.fanout grow)
  let start := (physicalEncodingSizeUnary State_blackBigonFanBudgetProgram).comp state
  exact (unaryMonomialMajorant 256 3).comp (addUnary.comp (start.fanout cost))

end SymPlGH.Record
