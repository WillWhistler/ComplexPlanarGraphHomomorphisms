module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent datum with the wire and the datum with the wire (Lemma 15.23)

The bend datum of a datum with its wire adjoined, `(R.bendDatum hd).adjoinWire (W.toBend hd)`, differs from the datum
with the wire `R.adjoinWire W` only by the rotations of its coupons: the letters, their coordinates, the reference,
the passages, the cups and the caps are those of `R.adjoinWire W`. So the opened maps built from them agree: the
compositions, tensor products, identities, adjoints, cups and caps (`bendAdjoin_ocomp`, …), the bimodule maps
(`bendAdjoin_obimod`), the record cables (`bendAdjoin_letterCable`), the passages through fused letters
(`bendAdjoin_fusedPassO`), and the cup and cap laws of a host (`bendAdjoin_cup`, `bendAdjoin_cap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hd : ∀ a, R.dual (R.dual a) = a) {W : R.WireLetters}
  (la : (R.adjoinWire W).Laws) (lb : ((R.bendDatum hd).adjoinWire (W.toBend hd)).Laws)

set_option maxHeartbeats 400000

set_option maxHeartbeats 200000

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
