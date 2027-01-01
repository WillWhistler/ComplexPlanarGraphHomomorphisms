module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedModLawsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeTurnedBase

/-!
# The whole turned laws at the cell's own codes (Lemmas 13.27 and 15.17)

Lemmas 13.27 and 15.17.

* `rnatBentTurnedBaseLaws_cell`: **the turned base laws hold at the premises of the host of the cell**: the data at
  every vacuum are the slot twists of the realized uncut host and of the realized passages and charts of the blocks,
  the base host is `ξ` times the crossed product of the blocks, and the base turned actions are modules for it.
* `rnatBentWholeTurnedLaws_cell`: **the module laws of the whole turned actions hold at the cell's own codes**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The turned base laws at the cell's own codes** (Lemmas 13.27 and 15.17). -/
theorem rnatBentTurnedBaseLaws_cell : RNatBentTurnedBaseLaws :=
  rnatBentTurnedBaseLaws_of rnatCellTurnedInputs_of

/-- **The module laws of the whole turned actions at the cell's own codes** (Lemma 15.17). -/
theorem rnatBentWholeTurnedLaws_cell : RNatBentWholeTurnedLaws :=
  rnatBentWholeTurnedLaws_of (rnatBentWholeTurnedInputs_of_base rnatBentTurnedBaseLaws_cell)

end SymPlGH.Evaluation.Odd.Record
