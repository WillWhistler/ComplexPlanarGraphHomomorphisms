module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# Laws of the strands of a host at the positions of a slot orbit (Lemmas 15.16 and 13.27)

Lemma 15.16 (the passage of the host is the cable of the strands of its two
vacua), Lemma 13.27 (the data at a position are the slot twists of the data at the base).

For opened maps of a record and a position `p` of a slot orbit, the laws of a strand at the base are read at `p`
through the slot twist carrying the base to `p`:

* `RecordDatum.SlotOrbit.mapAt_absorb_left`, `RecordDatum.SlotOrbit.mapAt_absorb_right`: **a passage absorbing the
  projection of its strand on either side at the base absorbs it at every position**;
* `RecordDatum.SlotOrbit.mapAt_partialIso`: **a passage followed by its adjoint is the projection of the strand beside
  the letter**, at every position, when it is at the base;
* `RecordDatum.RecordVacua.e_under_strands_of_orbit`: **the projection of a vacuum lies under the projection of its two
  strands** at a position when the base projection lies under the base projections of the strands.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace SlotOrbit

variable (O : SlotOrbit R) (p : O.V)

/-- **A passage absorbing the projection of its strand on the left at the base absorbs it at every position.** -/
theorem mapAt_absorb_left {a u : List (Fin R.letters)} {P : R.OMap a a} {Lc : R.OMap (a ++ u) (u ++ a)}
    (hP : R.OBimod laws P) (hL : R.OBimod laws Lc) (H : ocomp laws Lc (otensor laws P (oid laws u)) = Lc) :
    (wordRd laws (O.mapAt laws P p) ▷ (⟨u⟩ : WordCat laws)) ≫ wordRd laws (O.mapAt laws Lc p) =
      wordRd laws (O.mapAt laws Lc p) := by
  have h1 := congrArg (otwist laws (O.shift p)) H
  rw [otwist_ocomp laws _ hL.1, otwist_otensor, otwist_oid] at h1
  have h2 := congrArg (wordRd laws) h1
  rw [wordRd_ocomp laws (obimod_otensor (obimod_otwist laws _ hP) (obimod_oid laws u)) (obimod_otwist laws _ hL),
    wordRd_otensor_oid_right laws (obimod_otwist laws _ hP)] at h2
  exact h2

/-- **A passage absorbing the projection of its strand on the right at the base absorbs it at every position.** -/
theorem mapAt_absorb_right {a u : List (Fin R.letters)} {P : R.OMap a a} {Lc : R.OMap (a ++ u) (u ++ a)}
    (hP : R.OBimod laws P) (hL : R.OBimod laws Lc) (H : ocomp laws (otensor laws (oid laws u) P) Lc = Lc) :
    wordRd laws (O.mapAt laws Lc p) ≫ ((⟨u⟩ : WordCat laws) ◁ wordRd laws (O.mapAt laws P p)) =
      wordRd laws (O.mapAt laws Lc p) := by
  have h1 := congrArg (otwist laws (O.shift p)) H
  rw [otwist_ocomp laws _ (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid] at h1
  have h2 := congrArg (wordRd laws) h1
  rw [wordRd_ocomp laws (obimod_otwist laws _ hL) (obimod_otensor (obimod_oid laws u) (obimod_otwist laws _ hP)),
    wordRd_otensor_oid_left laws u (obimod_otwist laws _ hP)] at h2
  exact h2

/-- **A passage followed by its adjoint is the projection of its strand beside the letter** at every position, when it
is at the base. -/
theorem mapAt_partialIso {a u : List (Fin R.letters)} {P : R.OMap a a} {Lc : R.OMap (a ++ u) (u ++ a)}
    (hP : R.OBimod laws P) (hL : R.OBimod laws Lc)
    (H : ocomp laws (oadj laws Lc) Lc = otensor laws P (oid laws u)) :
    wordRd laws (O.mapAt laws Lc p) ≫ (wordDagger laws).adjoint (wordRd laws (O.mapAt laws Lc p)) =
      wordRd laws (O.mapAt laws P p) ▷ (⟨u⟩ : WordCat laws) := by
  have h1 := congrArg (otwist laws (O.shift p)) H
  rw [otwist_ocomp laws _ (obimod_oadj laws hL).1, otwist_oadj, otwist_otensor, otwist_oid] at h1
  have h2 := congrArg (wordRd laws) h1
  rw [wordRd_ocomp laws (obimod_otwist laws _ hL) (obimod_oadj laws (obimod_otwist laws _ hL)),
    wordRd_oadj laws (obimod_otwist laws _ hL), wordRd_otensor_oid_right laws (obimod_otwist laws _ hP)] at h2
  exact h2

end SlotOrbit

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **The projection of a vacuum at a position lies under the projections of its two strands** (Lemma 15.16), when
the projection at the position is the map at the position of a base projection lying under the base projections of
the strands, along an identification of the host word with the juxtaposition of the strand words. -/
theorem e_under_strands_of_orbit (O : SlotOrbit R) (v : X.V) (p : O.V) {a b : List (Fin R.letters)}
    (hab : a ++ b = X.host v) (e₀ : R.OMap (X.host v) (X.host v)) (he₀ : R.OBimod laws e₀)
    (he : X.e v = O.mapAt laws e₀ p) {Pa : R.OMap a a} {Pb : R.OMap b b} (hPa : R.OBimod laws Pa)
    (hPb : R.OBimod laws Pb)
    (H : ocomp laws (otensor laws Pa Pb) (ocast R hab.symm hab.symm e₀) = ocast R hab.symm hab.symm e₀) :
    X.rE v ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hab.symm) ≫
        (wordRd laws (O.mapAt laws Pa p) ⊗ₘ wordRd laws (O.mapAt laws Pb p)) =
      X.rE v ≫ eqToHom (congrArg (WordCat.mk (laws := laws)) hab.symm) := by
  have h1 := congrArg (otwist laws (O.shift p)) H
  rw [otwist_ocomp laws _ (leftLinear_otensor laws _ _), otwist_otensor, otwist_ocast] at h1
  have hc : R.OBimod laws (ocast R hab.symm hab.symm (otwist laws (O.shift p) e₀)) :=
    obimod_ocast _ _ (obimod_otwist laws _ he₀)
  have h2 := congrArg (wordRd laws) h1
  rw [wordRd_ocomp laws hc (obimod_otensor (obimod_otwist laws _ hPa) (obimod_otwist laws _ hPb)),
    wordRd_otensor laws (obimod_otwist laws _ hPa) (obimod_otwist laws _ hPb), wordRd_ocast] at h2
  have h3 := congrArg (fun f => eqToHom (congrArg (WordCat.mk (laws := laws)) hab.symm) ≫ f) h2
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h3
  have hr : X.rE v = wordRd laws (otwist laws (O.shift p) e₀) := congrArg (wordRd laws) he
  rw [hr]
  exact h3

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
