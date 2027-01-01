module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The one-letter turned actions on the opened words (Lemma 15.17)

Lemma 15.17.

`RecordVacua.wordRd_turnedSideRU`, `RecordVacua.wordRd_turnedSideLU`: on the opened words, the turned left action of
the host on `d` is `tensorAct` of the turned actions `turnLeftAct passD actD` of its two blocks, the second block
first, and the turned right action on `dᵛ` is the right action of the turned right actions `turnRightAct passDv† actDv`
of its two blocks, the first block first.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} (hB : B.Obimod)
include hB

/-- **The turned left action of the host on `d` on the opened words** is the action of the two blocks by their
turned actions, the second block first. -/
theorem wordRd_turnedSideRU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedSideRU B v hH) =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (by rw [hH]; rfl)) ≫
        tensorAct (X₁ := (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)) (X₂ := ⟨[d, R.dual d, d, R.dual d]⟩)
          (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
          (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false))) := by
  unfold turnedSideRU
  rw [wordRd_ocast, wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (obimod_turnD hB v false))
    (obimod_turnD hB v true), wordRd_otensor laws (obimod_oid laws _) (obimod_turnD hB v false), wordRd_oid,
    MonoidalCategory.id_tensorHom]
  unfold BlockLetterActs.turnD
  rw [wordRd_ocomp laws (hB.passD v false) (obimod_actD hB v false),
    wordRd_ocomp laws (hB.passD v true) (obimod_actD hB v true)]
  simp only [eqToHom_refl, Category.comp_id]
  unfold tensorAct turnLeftAct
  rw [show (α_ (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws) ⟨[d, R.dual d, d, R.dual d]⟩ ⟨[d]⟩).hom = 𝟙 _
    from rfl, Category.id_comp]

/-- **The turned right action of the host on `dᵛ` on the opened words** is the right action of the two blocks by
their turned right actions, the first block first. -/
theorem wordRd_turnedSideLU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.turnedSideLU B v hH) =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (by rw [hH]; rfl)) ≫
        (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d, R.dual d, d, R.dual d]⟩ ⟨[d, R.dual d, d, R.dual d]⟩).inv ≫
          (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)) ▷
            (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)) ≫
          turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false)) := by
  unfold turnedSideLU
  rw [wordRd_ocast, wordRd_ocomp laws (obimod_otensor (obimod_turnDv hB v true) (obimod_oid laws _))
    (obimod_turnDv hB v false), wordRd_otensor laws (obimod_turnDv hB v true) (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.tensorHom_id]
  unfold BlockLetterActs.turnDv
  rw [wordRd_ocomp laws (obimod_oadj laws (hB.passDv v true)) (obimod_actDv hB v true),
    wordRd_ocomp laws (obimod_oadj laws (hB.passDv v false)) (obimod_actDv hB v false)]
  simp only [eqToHom_refl, Category.comp_id]
  unfold turnRightAct
  rw [show (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d, R.dual d, d, R.dual d]⟩ ⟨[d, R.dual d, d, R.dual d]⟩).inv = 𝟙 _
    from rfl]
  erw [Category.id_comp]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
