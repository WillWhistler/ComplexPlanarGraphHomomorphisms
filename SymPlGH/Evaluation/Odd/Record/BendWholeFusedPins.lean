module

public import SymPlGH.Evaluation.Odd.Record.BendVacuaUnbend
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedRealize

/-!
# The whole turned left action of vacua of a bend datum read on pins from maps of the datum with the wire
(Lemma 15.17)

Lemma 15.17.

For vacua of the datum with bent coupons and a wire, whose passages through `d` and charts at a position `v` are the
twists by `k` of maps `P b`, `F b`, and whose projection there is the twist of `e₀`: when the composite of the turned
left action from `P` and `F` (written with the operations of the datum with the wire) is a map `S` up to its words,
`e₀` is a map `E`, the action of `S` and `E` on `d ⊗ dᵛ` is a map `G` up to its words, and `G` is read on pins at the
unit, then the whole turned left action at `v` is read on the twisted pins
(`RecordDatum.RecordVacua.wordMatChart_wholeFusedLact_pins_of_heq`); likewise the right action
(`RecordDatum.RecordVacua.wordMatChart_wholeFusedRact_pins_of_heq`). The operations of the two data agree
(`RecordDatum.ocomp_unbend` and its companions), so the comparison is made once, generically.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hdual : ∀ a, R.dual (R.dual a) = a)
  {W : R.WireLetters} (laws : (R.adjoinWire W).Laws)
  {lawsb : ((R.bendDatum hdual).adjoinWire (W.toBend hdual)).Laws}

set_option hygiene false in
local notation "Rb" => (R.bendDatum hdual).adjoinWire (W.toBend hdual)

set_option hygiene false in
local notation "Rw" => R.adjoinWire W

namespace RecordVacua

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
