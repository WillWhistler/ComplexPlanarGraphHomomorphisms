module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedStrandCables
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftBraid
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The host passing a letter by the record cable of its strands, at the positions of an orbit (Lemmas 13.27 and 15.16)

Lemmas 13.27, 15.16 and 15.17 (the data at a position are the slot
twists of the data at the base).

* `RecordDatum.leftLinear_ocomp_of`, `RecordDatum.leftLinear_strandCable`: left-linearity of composites and of the
  record cable of two strands;
* `RecordDatum.otwist_strandCable`: the slot twist of the record cable of two strands is the cable of the twists;
* `RecordDatum.otwist_letterCable_strandCable`: **the identity "the record cable of the host through a letter, after
  the projection, is the record cable of its two strands" is carried by every slot twist**;
* `RecordDatum.RecordVacua.pass_strandCable_of_letterCable`: **at a vacuum, the record identity gives the reading
  `(e ▷ c) rP = (e ▷ c) (strand cable)`**, the premise `hS` of `RecordVacua.turnedCut_element_of_strands`.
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

/-- A composite with a left-linear map on the output is left-linear. -/
theorem leftLinear_ocomp_of {u v w : List (Fin R.letters)} {g : R.OMap v w} (hg : R.LeftLinear g)
    (f : R.OMap u v) : R.LeftLinear (ocomp laws g f) := by
  rw [R.eq_leftExtend_atUnit laws hg, ocomp, compNode_leftExtend]
  exact R.leftLinear_leftExtend laws _

/-- The record cable of two strands is left-linear. -/
theorem leftLinear_strandCable {a b u : List (Fin R.letters)} (Pa : R.OMap a a) (La : R.OMap (a ++ u) (u ++ a))
    (Pb : R.OMap b b) (Lb : R.OMap (b ++ u) (u ++ b)) : R.LeftLinear (strandCable laws Pa La Pb Lb) :=
  leftLinear_ocast _ _ (leftLinear_ocomp_of (leftLinear_ocast _ _ (leftLinear_otensor laws La Pb)) _)

variable (laws) in
/-- **The slot twist of the record cable of two strands is the cable of the twists.** -/
theorem otwist_strandCable (g : R.Perms) {a b u : List (Fin R.letters)} (Pa : R.OMap a a)
    (La : R.OMap (a ++ u) (u ++ a)) (Pb : R.OMap b b) (Lb : R.OMap (b ++ u) (u ++ b)) :
    otwist laws g (strandCable laws Pa La Pb Lb) =
      strandCable laws (otwist laws g Pa) (otwist laws g La) (otwist laws g Pb) (otwist laws g Lb) := by
  unfold strandCable
  rw [otwist_ocast, otwist_ocomp laws g (leftLinear_ocast _ _ (leftLinear_otensor laws La Pb)), otwist_ocast,
    otwist_otensor, otwist_otensor]

variable (laws) in
/-- **The identity of the record cable of a host through a letter with the record cable of its two strands is
carried by every slot twist.** -/
theorem otwist_letterCable_strandCable (g : R.Perms) {h a b : List (Fin R.letters)} (hab : a ++ b = h)
    (c : Fin R.letters) (e : R.OMap h h) (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) (Pa : R.OMap a a)
    (La : R.OMap (a ++ [c]) ([c] ++ a)) (Pb : R.OMap b b) (Lb : R.OMap (b ++ [c]) ([c] ++ b))
    (H : letterCable laws e pass [c] =
      ocomp laws (ocast R (congrArg (· ++ [c]) hab) (congrArg ([c] ++ ·) hab) (strandCable laws Pa La Pb Lb))
        (otensor laws e (oid laws [c]))) :
    letterCable laws (otwist laws g e) (fun c => otwist laws g (pass c)) [c] =
      ocomp laws (ocast R (congrArg (· ++ [c]) hab) (congrArg ([c] ++ ·) hab)
          (strandCable laws (otwist laws g Pa) (otwist laws g La) (otwist laws g Pb) (otwist laws g Lb)))
        (otensor laws (otwist laws g e) (oid laws [c])) := by
  have h1 := congrArg (otwist laws g) H
  rw [otwist_letterCable, otwist_ocomp laws g (leftLinear_ocast _ _ (leftLinear_strandCable Pa La Pb Lb)),
    otwist_ocast, otwist_strandCable, otwist_otensor, otwist_oid] at h1
  exact h1

namespace RecordVacua

variable {X : RecordVacua laws} (hX : X.RecordLaws)
include hX

/-- **At a vacuum, the record cable of the host through a letter being the record cable of its two strands gives
the passage of the host after the projection as the strand cable** (Lemma 15.16). -/
theorem pass_strandCable_of_letterCable (v : X.V) {a b : List (Fin R.letters)} (hab : a ++ b = X.host v)
    (c : Fin R.letters) {Pa : R.OMap a a} {La : R.OMap (a ++ [c]) ([c] ++ a)} {Pb : R.OMap b b}
    {Lb : R.OMap (b ++ [c]) ([c] ++ b)} (hPa : R.OBimod laws Pa) (hLa : R.OBimod laws La) (hPb : R.OBimod laws Pb)
    (hLb : R.OBimod laws Lb)
    (H : letterCable laws (X.e v) (X.pass v) [c] =
      ocomp laws (ocast R (congrArg (· ++ [c]) hab) (congrArg ([c] ++ ·) hab) (strandCable laws Pa La Pb Lb))
        (otensor laws (X.e v) (oid laws [c]))) :
    (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫
        eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [c]) hab.symm)) ≫
        wordRd laws (strandCable laws Pa La Pb Lb) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hab)) := by
  have hS : R.OBimod laws (strandCable laws Pa La Pb Lb) :=
    obimod_ocast _ _ (obimod_ocomp (obimod_ocast _ _ (obimod_otensor hLa hPb)) (obimod_otensor hPa hLb))
  have h1 := congrArg (wordRd laws) H
  rw [wordRd_letterCable laws (X.obimod_e v) (X.obimod_pass v) [c], wcable_single c (rP_e hX v c),
    wordRd_ocomp laws (obimod_otensor (X.obimod_e v) (obimod_oid laws [c])) (obimod_ocast _ _ hS),
    wordRd_otensor laws (X.obimod_e v) (obimod_oid laws [c]), wordRd_oid, MonoidalCategory.tensorHom_id,
    wordRd_ocast] at h1
  rw [e_rP hX v c]
  exact h1

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
