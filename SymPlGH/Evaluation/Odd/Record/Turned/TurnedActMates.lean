module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Decision.Spaces.Pair.LetterActionBends

/-!
# The mates of the one-letter actions of a block through its chart (Lemmas 15.17 and 15.18)

Lemma 15.17 (a block acts on `Wᵛ e` and `eW` in the middle by the `C`-actions: the right
action on `Sᵛ`, the left action on `S`, through its chart into the middle pair), Lemma 15.18.

For the block data `B` of a host of two blocks and an exact pairing of `⟨[dᵛ]⟩` with `⟨[d]⟩` at the opened words whose
evaluation is the reading of the cap of `d` with `dᵛ`:

* `BlockLetterActs.wordRd_actD`, `BlockLetterActs.wordRd_actDv`: the readings of the right action of a block on `d`
  and of its left action on `dᵛ` are the actions `chartActR`, `chartActL` through the reading of its chart;
* `BlockLetterActs.wordRd_actDv_eq_leftBend`: **the left action of a block on `dᵛ` is the bend of its right action on
  `d`** (`Decision.Spaces.Pair.leftBend_chartActR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair (chartActR chartActL letterLeftBend leftBend_chartActR
  rightAdjointMate_unitAct)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} (B : X.BlockLetterActs d) (hB : B.Obimod)
  (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
  (hε : P.evaluation' = wordRd laws (capDual laws d B.hdd))

include hB hε in
/-- **The reading of the right action of a block on `d` is the right action through the reading of its chart.** -/
theorem BlockLetterActs.wordRd_actD (v : X.V) (b : Bool) :
    letI := P
    wordRd laws (B.actD v b) = chartActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws (B.chart v b)) := by
  let _ := P
  have e1 : wordRd laws (B.actD v b) =
      ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws (B.chart v b)) ≫ (wordRd laws (capDual laws d B.hdd) ▷
        (⟨[d]⟩ : WordCat laws)) := by
    have h1 : R.OBimod laws (otensor laws (oid laws [d]) (B.chart v b)) :=
      obimod_otensor (obimod_oid laws [d]) (hB.chart v b)
    have h2 : R.OBimod laws (rightActD laws d B.hdd) := obimod_rightActD d B.hdd
    have h3 : wordRd laws (rightActD laws d B.hdd) =
        wordRd laws (capDual laws d B.hdd) ▷ (⟨[d]⟩ : WordCat laws) :=
      wordRd_otensor_oid_right laws (obimod_capDual d B.hdd) [d]
    have h4 := wordRd_otensor_oid_left laws [d] (hB.chart v b)
    unfold BlockLetterActs.actD
    rw [wordRd_ocomp laws h1 h2, h3, h4]
  have e2 : (ε_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) = wordRd laws (capDual laws d B.hdd) := hε
  have hα : (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ⟨[d]⟩).inv = 𝟙 _ := rfl
  rw [e1, chartActR, e2, hα, leftUnitor_hom_word, Category.id_comp, Category.comp_id]

include hB hε in
/-- **The reading of the left action of a block on `dᵛ` is the left action through the reading of its chart.** -/
theorem BlockLetterActs.wordRd_actDv (v : X.V) (b : Bool) :
    letI := P
    wordRd laws (B.actDv v b) = chartActL (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws (B.chart v b)) := by
  let _ := P
  have e1 : wordRd laws (B.actDv v b) =
      (wordRd laws (B.chart v b) ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁
        wordRd laws (capDual laws d B.hdd)) := by
    have h1 : R.OBimod laws (otensor laws (B.chart v b) (oid laws [R.dual d])) :=
      obimod_otensor (hB.chart v b) (obimod_oid laws [R.dual d])
    have h2 : R.OBimod laws (leftActDv laws d B.hdd) := obimod_leftActDv d B.hdd
    have h3 : wordRd laws (leftActDv laws d B.hdd) =
        (⟨[R.dual d]⟩ : WordCat laws) ◁ wordRd laws (capDual laws d B.hdd) :=
      wordRd_otensor_oid_left laws [R.dual d] (obimod_capDual d B.hdd)
    have h4 := wordRd_otensor_oid_right laws (hB.chart v b) [R.dual d]
    unfold BlockLetterActs.actDv
    rw [wordRd_ocomp laws h1 h2, h3, h4]
  have e2 : (ε_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) = wordRd laws (capDual laws d B.hdd) := hε
  have hα : (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ⟨[R.dual d]⟩).hom = 𝟙 _ := rfl
  have hρ : (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  rw [e1, chartActL, e2, hα, hρ, Category.id_comp, Category.comp_id]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
