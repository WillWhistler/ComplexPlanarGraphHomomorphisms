module

public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedReceipt
public import SymPlGH.Problem.Folded.FoldedInteriorVacuumRoster

/-!
# Print the one source born with a detached black leaf
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackLeafDetachedVacuumRow := natBitEncoding
abbrev Pair_blackLeafDetachedVacuumRow := prodBitEncoding N_blackLeafDetachedVacuumRow N_blackLeafDetachedVacuumRow
abbrev B_blackLeafDetachedVacuumRow := boolBitEncoding
abbrev BlackLeafDetachedVacuumRow.Tip := prodBitEncoding N_blackLeafDetachedVacuumRow B_blackLeafDetachedVacuumRow
open BlackLeafDetachedVacuumRow
abbrev Label_blackLeafDetachedVacuumRow := optionBitEncoding Pair_blackLeafDetachedVacuumRow
abbrev BlackLeafDetachedVacuumRow.Receipt := blackLeafDetachedOwnerReceiptBits
abbrev Input_blackLeafDetachedVacuumRow := prodBitEncoding Receipt N_blackLeafDetachedVacuumRow

/-- An allocated source name and the actual detached key produce
one slot, on the same shore as the original COPY tip. -/
def blackLeafDetachedVacuumRowProgram : Program (BlackLeafDetachedOwnerReceipt × ℕ) FoldedOwnerVacuumRow
    Input_blackLeafDetachedVacuumRow foldedOwnerVacuumRowBits := by
  let receipt := projectFirst Receipt N_blackLeafDetachedVacuumRow
  let tip := (projectFirst Tip (prodBitEncoding N_blackLeafDetachedVacuumRow Pair_blackLeafDetachedVacuumRow)).comp receipt
  let shore := (projectSecond N_blackLeafDetachedVacuumRow B_blackLeafDetachedVacuumRow).comp tip
  let key := (projectSecond N_blackLeafDetachedVacuumRow N_blackLeafDetachedVacuumRow).comp ((projectSecond N_blackLeafDetachedVacuumRow Pair_blackLeafDetachedVacuumRow).comp
    ((projectSecond Tip (prodBitEncoding N_blackLeafDetachedVacuumRow Pair_blackLeafDetachedVacuumRow)).comp receipt))
  let present := (optionSome Pair_blackLeafDetachedVacuumRow).comp ((projectSecond Receipt N_blackLeafDetachedVacuumRow).fanout key)
  let vacant := constant Input_blackLeafDetachedVacuumRow Label_blackLeafDetachedVacuumRow none
  exact (selectByBool foldedOwnerVacuumRowBits).comp
    (shore.fanout ((present.fanout vacant).fanout (vacant.fanout present)))

end SymPlGH.Record
