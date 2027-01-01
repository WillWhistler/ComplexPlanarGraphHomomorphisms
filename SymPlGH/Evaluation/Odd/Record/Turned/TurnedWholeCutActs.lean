module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpLaws
public import SymPlGH.Evaluation.Odd.Record.RightStateActBlocks

/-!
# The actions of the cut units through the whole turned actions (Lemma 15.17)

Lemma 15.17.

The whole turned actions carry the projection of the vacuum, which fixes the cut units. So the action of a cut unit
through the whole turned left action on `d` is its action through `ξ` times the turned action
(`RecordDatum.RecordVacua.copyStateAct_wholeTurnedR`), and likewise from the right on `dᵛ`
(`RecordDatum.RecordVacua.rightStateAct_wholeTurnedL`): the module laws of the whole turned actions
(`BentCellPremises.WholeTurnedLaws`) feed the block laws of `turnedSideR_copyLaws` and `turnedSideL_copyLaws`.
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

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **A cut unit acts through the whole turned left action as through `ξ` times the turned action.** -/
theorem copyStateAct_wholeTurnedR (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    copyStateAct (X.wholeTurnedR B ξ v hH) (X.rU v ≫ X.rQ v k) =
      copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) := by
  have hT := obimod_turnedSideRU (B := B) hB v hH
  rw [wordRd_smul laws ξ hT (obimod_smul ξ hT)]
  unfold copyStateAct wholeTurnedR
  simp only [Linear.comp_smul]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, hX.Q_supp v k]

/-- **A cut unit acts through the whole turned right action as through `ξ` times the turned action.** -/
theorem rightStateAct_wholeTurnedL (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    rightStateAct (X.wholeTurnedL B ξ v hH) (X.rU v ≫ X.rQ v k) =
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) := by
  have hT := obimod_turnedSideLU (B := B) hB v hH
  rw [wordRd_smul laws ξ hT (obimod_smul ξ hT)]
  unfold rightStateAct wholeTurnedL
  simp only [Linear.comp_smul]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hX.Q_supp v k]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
