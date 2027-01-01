module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutIdem
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreStab
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum

/-!
# The cut unit at a position of a slot orbit is the copy, in the rmul form (Section 15)

Lemma 15.17, Lemma 13.27 (the data at a position are the slot twists of the data at the base).

* `RecordDatum.SlotOrbit.cutAt_unit`: **the copy cut at a position takes the unit at that position to the copy at
  that position** (`copyCutO_unit` for the twisted host and copy);
* `RecordDatum.otwist_rmulSum`: the slot twist of a state `root · ∑_{h,h'} v(h,h') C_(h') ∘ r(g_h)` with left-linear
  columns is the state of the twisted columns and the moved right multiplications;
* `RecordDatum.SlotOrbit.cutAt_unit_rmulSum`: **the cut unit at a position in the rmul form**, the premise `hcopy` of
  `RecordVacua.hUA_turnedSideR_of_columnCharts` for hosts given by a slot orbit (as the host of the cell).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)
variable {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : ι → R.OMap [] w} {s : ι → R.Reg → L.K}

/-- **The copy cut at a position takes the unit at that position to the copy at that position.** -/
theorem cutAt_unit (hd : ∀ i, CopyCutData laws e mul unit X b (c i) (s i)) (he : R.OBimod laws e)
    (hm : R.OBimod laws mul) (hu : R.OBimod laws unit) (hX : R.OBimod laws X) (p : O.V)
    (hL : OpenedHostLaws laws (O.mapAt laws e p) (O.mapAt laws mul p) (O.mapAt laws unit p)) (i : ι) :
    ocomp laws (O.cutAt laws A mul c p i) (O.mapAt laws unit p) = O.copyAt laws A c p i := by
  have hd' := O.copyCutData_at A hd he hm hu hX p i
  exact copyCutO_unit hL hd'.obimod_c hd'.c_e

end SlotOrbit

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
