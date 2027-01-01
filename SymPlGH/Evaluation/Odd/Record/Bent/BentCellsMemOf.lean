module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestTy
public import SymPlGH.Evaluation.Odd.Record.EntryBentOwn
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLiftCore
public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2CopyCutsHL
public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2CentreCut
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPinRuleSorted
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleHrule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyCutsOwn
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsTySelectors
public import SymPlGH.Util.KernelRefl

/-!
# The cell premises with the member laws at every record frame

Lemmas 15.16, 15.17, 15.19 and 15.24.

The data of the host of the cell with the member laws (`rnatBentCellDataMem_of_partsTy`) from the double crossing of
the uncut host (`rnatHostLiftCore`), the double crossing of the copies (`rnatBentC2_of_copyCutsHL`), the pin rule of the
sorted copies (`rnatBentPinRule_of_sortedCopies`), the copy cut data of the copies of the centre (`rnatBentCopyCuts`),
the class laws at the class corners and the laws of the turned pair actions at any type give the cell premises with
the member laws at every record frame (`rnatBentCellsMem_ofTurned`, `rnatBentCellsMem_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The cell premises with the member laws at every record frame from the class laws and the turned laws at any
type** (Lemmas 15.16, 15.17, 15.19 and 15.24). -/
theorem rnatBentCellsMem_ofTurned (hcls : RNatBentClassLaws) (hturn : RNatBentTurnedLawsTyZMem) : RNatBentCellsMem := by
  have hcore : RNatHostLiftCore := by kernel_exact @rnatHostLiftCore
  have hpin : RNatBentPinRule := by kernel_exact @rnatBentPinRule_of_sortedCopies @rnatBentSortedCopiesRule
  have hC2 : RNatBentC2 := by kernel_exact @rnatBentC2_of_copyCutsHL @rnatBentCopyCutsHL
  have hcut : RNatBentCopyCuts := by kernel_exact @rnatBentCopyCuts
  have hdata : RNatBentCellDataMem := @rnatBentCellDataMem_of_partsTy @hcore @hC2 @hpin @hcut @hcls @hturn
  have hown : RNatBentCellsOwnMem := @rnatBentCellsOwnMem_of_data @hdata
  exact @rnatBentCellsMem_of_own @hown

/-- **The cell premises with the member laws at every record frame from the class laws and the selectors of the centre
at the members** (Lemmas 15.17, 15.19 and 15.24): the laws of the turned pair actions at any type from the
left and right selectors (`rnatBentTurnedLawsTyZMem_of_selectors`). -/
theorem rnatBentCellsMem_of (hcls : RNatBentClassLaws) (hSL : RNatBentCentreSelectorLeftHJMem)
    (hSR : RNatBentCentreSelectorRightHJMem) : RNatBentCellsMem := by
  have hturn : RNatBentTurnedLawsTyZMem := @rnatBentTurnedLawsTyZMem_of_selectors @hSL @hSR
  exact @rnatBentCellsMem_ofTurned @hcls @hturn

end SymPlGH.Evaluation.Odd.Record
