module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedStrandPositions
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum

/-!
# The host passing a letter by the record cable of its strands at every position of a slot orbit
(Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16 (the data at a position are the slot twists of
the data at the base).

`RecordDatum.RecordVacua.pass_strandCable_of_orbit`: **for vacua whose projections and passages at a position are the
maps at the position of base maps, the record cable of the base host through a letter being the record cable of its
two strands gives, at every position, the passage of the host after the projection as the strand cable of the maps at
the position**: the premise `hS` of `RecordVacua.turnedCut_element_of_strands` at the positions of a slot orbit.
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

namespace RecordVacua

variable {X : RecordVacua laws} (hX : X.RecordLaws)
include hX

/-- **The passage of the host through a letter at a position of a slot orbit, after the projection, is the strand
cable of the maps at the position** (Lemmas 13.27 and 15.16), when the projection and the passages at the
position are the maps at the position of base maps whose record cable through the letter is the record cable of two
strands. -/
theorem pass_strandCable_of_orbit (O : SlotOrbit R) (v : X.V) (p : O.V) {a b : List (Fin R.letters)}
    (hab : a ++ b = X.host v) (c : Fin R.letters) (e₀ : R.OMap (X.host v) (X.host v))
    (pass₀ : ∀ c, R.OMap (X.host v ++ [c]) ([c] ++ X.host v)) (he : X.e v = O.mapAt laws e₀ p)
    (hpass : ∀ c, X.pass v c = O.mapAt laws (pass₀ c) p) {Pa : R.OMap a a} {La : R.OMap (a ++ [c]) ([c] ++ a)}
    {Pb : R.OMap b b} {Lb : R.OMap (b ++ [c]) ([c] ++ b)} (hPa : R.OBimod laws Pa) (hLa : R.OBimod laws La)
    (hPb : R.OBimod laws Pb) (hLb : R.OBimod laws Lb)
    (H : letterCable laws e₀ pass₀ [c] =
      ocomp laws (ocast R (congrArg (· ++ [c]) hab) (congrArg ([c] ++ ·) hab) (strandCable laws Pa La Pb Lb))
        (otensor laws e₀ (oid laws [c]))) :
    (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
      (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫
        eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg (· ++ [c]) hab.symm)) ≫
        wordRd laws (strandCable laws (O.mapAt laws Pa p) (O.mapAt laws La p) (O.mapAt laws Pb p)
          (O.mapAt laws Lb p)) ≫
          eqToHom (congrArg (WordCat.mk (laws := laws)) (congrArg ([c] ++ ·) hab)) := by
  have Hv := otwist_letterCable_strandCable laws (O.shift p) hab c e₀ pass₀ Pa La Pb Lb H
  have hpass' : X.pass v = fun c => otwist laws (O.shift p) (pass₀ c) := funext hpass
  have Hx : letterCable laws (X.e v) (X.pass v) [c] =
      ocomp laws (ocast R (congrArg (· ++ [c]) hab) (congrArg ([c] ++ ·) hab)
          (strandCable laws (O.mapAt laws Pa p) (O.mapAt laws La p) (O.mapAt laws Pb p) (O.mapAt laws Lb p)))
        (otensor laws (X.e v) (oid laws [c])) := by
    rw [he, hpass']
    exact Hv
  exact pass_strandCable_of_letterCable hX v hab c (obimod_otwist laws _ hPa) (obimod_otwist laws _ hLa)
    (obimod_otwist laws _ hPb) (obimod_otwist laws _ hLb) Hx

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
