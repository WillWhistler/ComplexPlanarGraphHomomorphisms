module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartFactors
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.RecordChainRead

/-!
# The chart of an opened map commuting with an action commutes with the chart of the action (Section 15)

Section 15.

If an opened bimodule map `g` satisfies the reader law `(1_h ⊗ g) W = W g` (or `(g ⊗ 1_h) W = W g`), its value at the
unit commutes with the chart of `W` in the sense of `ChartCommL` (`ChartCommR`): the chart of `1_h ⊗ g` is the loop
of the value of `g` at the unit (`chartCommL_of_comm`, `chartCommR_of_comm`). So a factor of the chart of a piece
that is the value of such a map at the unit is a commuting factor. A square `W (1_h ⊗ ζ) = ζ W` of opened maps is
kept by every slot twist (`square_otwist`, Lemma 13.27: the slot arrows act by conjugation with `α_g`), so a square of
an untwisted action gives the square of the twisted one; a square of opened maps gives commuting values at the unit
(`chartCommL_of_osquare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map with the right reader law has a commuting chart.** -/
theorem chartCommR_of_comm {h v : List (Fin R.letters)} {g : R.OMap v v} (hg : R.OBimod laws g)
    (W : (⟨v⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨v⟩)
    (hcomm : (wordRd laws g ▷ (⟨h⟩ : WordCat laws)) ≫ W = W ≫ wordRd laws g) :
    ChartCommR (wordMatChart laws W) (appendEquiv R.letterDim v h) (R.unitValC laws g) := by
  have ew : wordRd laws g ▷ (⟨h⟩ : WordCat laws) = wordRd laws (otensor laws g (oid laws h)) := by
    rw [wordRd_otensor laws hg (obimod_oid laws h), wordRd_oid, MonoidalCategory.tensorHom_id]
  have e := congrArg (wordMatChart laws) hcomm
  rw [wordMatChart_comp, wordMatChart_comp, ew, wordMatChart_wordRd laws (obimod_otensor hg (obimod_oid laws h)),
    unitValC_otensor_oid, wordMatChart_wordRd laws hg] at e
  exact e

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
