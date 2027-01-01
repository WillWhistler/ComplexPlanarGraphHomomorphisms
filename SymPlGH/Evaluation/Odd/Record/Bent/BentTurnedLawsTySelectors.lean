module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsTyCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorLawsSelectorMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorLawsSelectorRightMem
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMatesCommOfMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSandwichPlacesOfMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorLawsLeftHJOfMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentJCopyFactorRightMem

/-!
# The laws of the turned pair actions at the members from the selectors of the centre
(Lemmas 15.16, 15.17, 15.18 and 15.24)

Lemmas 13.19, 15.16, 15.17, 15.18 and 15.24.

At the cell's own codes, the selectors of the centre at the left and right copied factors
(`RNatBentCentreSelectorLeftHJMem`, `RNatBentCentreSelectorRightHJMem`) give the laws of the turned pair actions at the
members at any type (`RNatBentTurnedLawsTyZMem`): the selector form of the factor laws with the copied factors
(`rnatBentJCopyFactorLeftHJMem`, `rnatBentJCopyFactorRightHJMem`) and the places of the sandwiched factors
(`rnatBentSandwichPlacesLeftMem`) give the commutation of the slot pieces with the whole turned left and right
actions; the mirror gives it at the genuine dual pieces from the other side; together they give the commutation of
the cut readers with the whole turned actions at the members (`rnatBentTurnedLawsTyZMem_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The laws of the turned pair actions at the members from the selectors of the centre**
(Lemmas 15.16, 15.17, 15.18 and 15.24): at the cell's own codes, from the selectors of the centre at
the left and right copied factors. -/
theorem rnatBentTurnedLawsTyZMem_of_selectors (hSL : RNatBentCentreSelectorLeftHJMem)
    (hSR : RNatBentCentreSelectorRightHJMem) : RNatBentTurnedLawsTyZMem :=
  have sl : RNatBentSlotsCommLeftOwnMem := rnatBentSlotsCommLeftOwnMem_of_factorLawsHJSMem
    rnatBentSandwichPlacesLeftMem (rnatBentSlotFactorLawsLeftHJSMem_of rnatBentJCopyFactorLeftHJMem hSL)
  have sr : RNatBentSlotsCommRightOwnMem := rnatBentSlotsCommRightOwnMem_of_factorLawsHJSMem
    rnatBentSandwichPlacesLeftMem (rnatBentSlotFactorLawsRightHJSMem_of rnatBentJCopyFactorRightHJMem hSR)
  rnatBentTurnedLawsTyZMem_of
    (rnatBentWholeReadersLeftMem_of_slotsMatesComm sl (rnatBentMatesCommLeftMem_of_mirrorAt sr))
    (rnatBentWholeReadersRightMem_of_slotsComm sr (rnatBentMatesCommRightMem_of_mirrorAt sl))

end SymPlGH.Evaluation.Odd.Record
