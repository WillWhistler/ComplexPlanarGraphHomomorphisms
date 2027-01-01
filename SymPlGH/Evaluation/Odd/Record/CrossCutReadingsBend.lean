module

public import SymPlGH.Evaluation.Odd.Record.CrossCutReadings
public import SymPlGH.Evaluation.Odd.Record.BendAdjoinBridge

/-!
# The readings at the bent datum of the cut laws of a self-crossing at the datum with the wire

Section 15, Lemmas 15.16 and 15.17.

The bend datum of a datum with its wire adjoined has the opened maps of the datum with the wire, composed, tensored,
adjoined and identified alike (`BendAdjoinBridge`). So the cut laws of a self-crossing written at the datum with the
wire give the crossing laws of the readings at the bend datum (`wordRd_cross_supp_bend`, …, `wordRd_cross_braid_bend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hd : ∀ a, R.dual (R.dual a) = a) {W : R.WireLetters}
  (la : (R.adjoinWire W).Laws) (lb : ((R.bendDatum hd).adjoinWire (W.toBend hd)).Laws)
  {w : List (Fin (R.adjoinWire W).letters)} {e : (R.adjoinWire W).OMap w w}
  {mul : (R.adjoinWire W).OMap (w ++ w) w} {unit : (R.adjoinWire W).OMap [] w}
  {X : (R.adjoinWire W).OMap (w ++ w) (w ++ w)}

set_option hygiene false in
local notation "HW" => (⟨w⟩ : WordCat lb)

set_option hygiene false in
local notation "AHa" => ocast (R.adjoinWire W) (List.append_assoc w w w).symm rfl (otensor la e (otensor la e e))

set_option hygiene false in
local notation "AIa" => ocast (R.adjoinWire W) (List.append_assoc w w w) rfl (otensor la (otensor la e e) e)

variable {la lb}

set_option maxHeartbeats 1200000

set_option maxHeartbeats 200000

set_option maxHeartbeats 2120000

set_option maxHeartbeats 200000

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
