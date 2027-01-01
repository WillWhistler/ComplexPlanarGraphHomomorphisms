module

public import SymPlGH.Problem.BlackLeaf.BlackLeafBaseFanCommands
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterPaths

/-!
# Insert each surviving base mate at the root end of its path

The old outer paths run from the COPY product to the host. The new
mate visits the COPY end before the old outer path. The same order
places the mate before the earlier word at the original live flag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackLeafBaseFanOrders := natBitEncoding
abbrev BlackLeafBaseFanOrders.Names := listBitEncoding N_blackLeafBaseFanOrders
open BlackLeafBaseFanOrders
abbrev B_blackLeafBaseFanOrders := boolBitEncoding
abbrev BlackLeafBaseFanOrders.Order := listBitEncoding B_blackLeafBaseFanOrders
abbrev BlackLeafBaseFanOrders.Receipt := blackBigonStackReplayOutputBits
abbrev BlackLeafBaseFanOrders.Visits := listBitEncoding (prodBitEncoding N_blackLeafBaseFanOrders N_blackLeafBaseFanOrders)

/-- Print one root-end order row for every actual second-stack
visit, indexed by the unchanged live corner directory. -/
def blackLeafBaseFanOrdersProgram : Program (BlackBigonStackReplayOutput × List ℕ) (List (List Bool))
    (prodBitEncoding Receipt Names) (listBitEncoding Order) := by
  let receipt := projectFirst Receipt Names
  let visits := (projectSecond blackBigonProjectedReplayOutputBits (prodBitEncoding Names (prodBitEncoding Visits Visits))).comp receipt
  let base := (projectSecond Visits Visits).comp ((projectSecond Names (prodBitEncoding Visits Visits)).comp visits)
  let row := (mapFramedList (constant N_blackLeafBaseFanOrders B_blackLeafBaseFanOrders false)).comp (projectSecond Receipt Names)
  exact (retainedWordRow (projectFirst Order (prodBitEncoding N_blackLeafBaseFanOrders N_blackLeafBaseFanOrders))).comp (row.fanout base)

end SymPlGH.Record
