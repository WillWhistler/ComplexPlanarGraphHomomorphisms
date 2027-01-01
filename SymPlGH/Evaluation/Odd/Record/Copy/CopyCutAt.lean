module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutIdem
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions

/-!
# The unit after the block cut at a position is the copy there (Section 15)

Lemma 15.17 (the lifted vacuum cut by multiplication with its own lifted block unit),
Lemma 13.27 (the slot arrows move the copies).

* `RecordDatum.SlotOrbit.unit_cutAt`: at every position of a slot orbit, the copy cut of a label after the unit is the
  copy of the label at that position (`copyCutO_unit` at the twisted laws, `copyCutData_at`);
* `RecordDatum.SlotOrbit.rU_rQ_eq_copy`: its reading, `U_v Q_v,i = c_v,i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)
  {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : ι → R.OMap [] w} {s : ι → R.Reg → L.K}

/-- **The copy cut of a label at a position after the unit there is the copy of the label at that position.** -/
theorem unit_cutAt (hL : OpenedHostLaws laws e mul unit) (hd : ∀ i, CopyCutData laws e mul unit X b (c i) (s i))
    (hX : R.OBimod laws X) (p : O.V) (i : ι) :
    ocomp laws (O.cutAt laws A mul c p i) (O.mapAt laws unit p) = O.copyAt laws A c p i := by
  have hdp := O.copyCutData_at A hd hL.obimod_e hL.obimod_mul hL.obimod_unit hX p i
  exact copyCutO_unit (hL.twist (O.shift p)) hdp.obimod_c hdp.c_e

/-- **The reading of the unit followed by the block cut at a position is the copy at that position**:
`U_v Q_v,i = c_v,i`. -/
theorem rU_rQ_eq_copy (hL : OpenedHostLaws laws e mul unit) (hd : ∀ i, CopyCutData laws e mul unit X b (c i) (s i))
    (hX : R.OBimod laws X) (p : O.V) (i : ι) :
    wordRd laws (O.mapAt laws unit p) ≫ wordRd laws (O.cutAt laws A mul c p i) =
      wordRd laws (O.copyAt laws A c p i) := by
  have hdp := O.copyCutData_at A hd hL.obimod_e hL.obimod_mul hL.obimod_unit hX p i
  have hLp := hL.twist (O.shift p)
  exact (wordRd_ocomp laws hLp.obimod_unit (obimod_copyCutO hLp.obimod_mul hdp.obimod_c)).symm.trans
    (congrArg (wordRd laws) (O.unit_cutAt A hL hd hX p i))

end SlotOrbit

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
