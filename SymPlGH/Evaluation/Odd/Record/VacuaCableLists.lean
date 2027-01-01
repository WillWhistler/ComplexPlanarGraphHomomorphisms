module

public import SymPlGH.Evaluation.Odd.Record.VacuaCableRealized
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor

/-!
# Naturality of a cable along identifications of words (Lemma 15.17)

See Lemma 15.17.

The cable through a word depends on the word only up to the identification of equal words (`letterCable_congr_list`),
and naturality of a cable for an opened map is carried by the identifications of its words
(`CabNatO.ocast`); the coordinates of a juxtaposition follow the identification of either word
(`appendIdx_cast_right`, `appendIdx_cast_left`).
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

/-- **The record cable through equal words**: the cable through the second is the cable through the first along the
identification of the words. -/
theorem letterCable_congr_list {h : List (Fin R.letters)} (e : R.OMap h h)
    (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) {x x' : List (Fin R.letters)} (hx : x = x') :
    letterCable laws e pass x' =
      ocast R (congrArg (h ++ ·) hx) (congrArg (· ++ h) hx) (letterCable laws e pass x) := by
  subst hx
  rfl

/-- **Naturality of a cable is carried by the identifications of the words of an opened map.** -/
theorem CabNatO.ocast {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}
    {x y x' y' : List (Fin R.letters)} (hx : x = x') (hy : y = y') {f : R.OMap x y}
    (nf : CabNatO (E := E) (p := p) f) : CabNatO (E := E) (p := p) (RecordDatum.ocast R hx hy f) := by
  subst hx hy
  exact nf

/-- **Coordinates of a juxtaposition along an identification of the second word.** -/
theorem appendIdx_cast_right {u x x' : List (Fin R.letters)} {Yu T : Type} (hx : x = x')
    (eu : WordIdx R.letterDim u ≃ Yu) (et : WordIdx R.letterDim x' ≃ T) :
    (Equiv.cast (congrArg (WordIdx R.letterDim) (congrArg (u ++ ·) hx))).trans (appendIdx eu et) =
      appendIdx eu ((Equiv.cast (congrArg (WordIdx R.letterDim) hx)).trans et) := by
  subst hx
  exact Equiv.ext fun _ => rfl

/-- **Coordinates of a juxtaposition along an identification of the first word.** -/
theorem appendIdx_cast_left {u u' x : List (Fin R.letters)} {Yu T : Type} (hu : u = u')
    (eu : WordIdx R.letterDim u' ≃ Yu) (et : WordIdx R.letterDim x ≃ T) :
    (Equiv.cast (congrArg (WordIdx R.letterDim) (congrArg (· ++ x) hu))).trans (appendIdx eu et) =
      appendIdx ((Equiv.cast (congrArg (WordIdx R.letterDim) hu)).trans eu) et := by
  subst hu
  exact Equiv.ext fun _ => rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
