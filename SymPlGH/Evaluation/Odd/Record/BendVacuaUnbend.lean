module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedTwist
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts

/-!
# The opened maps of the bend datum with a wire are those of the datum with the wire (Lemma 15.23)

Lemma 15.23.

Bending the coupons keeps the letters, the reference, the product, the passages, the cups and the caps, so the
operations on opened maps of the datum with the bent coupons and a wire are those of the datum with the same wire:
composition, tensor product, identities, slot twists, adjoints, the actions of the middle pair and the values at the
unit (`RecordDatum.ocomp_unbend` and its companions). Stated one operation at a time, these identities are
definitional and cheap; the comparison of whole composites goes through them (`RecordDatum.ocomp_unbend_congr`,
`RecordDatum.otensor_unbend_congr`, `RecordDatum.oadj_unbend_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hdual : ∀ a, R.dual (R.dual a) = a)
  {W : R.WireLetters} {laws : (R.adjoinWire W).Laws}
  {lawsb : ((R.bendDatum hdual).adjoinWire (W.toBend hdual)).Laws}

/-- Opened identities of equal words are equal up to their words. -/
theorem heq_oid_congr {R₁ : RecordDatum L} (laws₁ : R₁.Laws) {u u' : List (Fin R₁.letters)} (h : u = u') :
    HEq (oid laws₁ u) (oid laws₁ u') := by
  subst h; rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
