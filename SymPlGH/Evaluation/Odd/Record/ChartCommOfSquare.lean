module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartFactors
public import SymPlGH.Evaluation.Odd.Record.SideLetterActions
public import SymPlGH.Evaluation.Odd.Structure.MidActSideComm

/-!
# The chart commutation of a factor from the square of an opened map (Lemma 15.17)

Lemma 15.17.

The chart of `1_h ⊗ g` is the loop of the value at the unit of `g` through the passage of `h`, so the square
`(1_h ⊗ g) W = W g` of an opened bimodule map `g` with a left action `W` in the category of opened words is the chart
commutation of its value at the unit (`chartCommL_of_square`). For a cut reader `φ† (z Θ) φ` carried along an isometry
`φ` with `U(φ) = 1 ⊗ U` the value at the unit is the conjugate `pieceConj U ((L_z ⊗ 1) U(Θ))`
(`chartCommL_pieceConj_of_square`): a factor of the reading of a piece commutes with the chart of `W` as soon as it is
the reading of a map commuting with `W`.

An element `s : 𝟙 ⟶ X ⊗ Y` acting in the middle of a pair `Md ⊗ M`, by a right action `f` of `X` on `Md` and a left
action `g` of `Y` on `M`, commutes with a left action of a host on the first letter which commutes with `f`
(`Structure.midAct_leftFirst_comm`); read on the charts this is the chart commutation of the middle action with the
action on the first letter (`chartCommL_midAct_pairL`).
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

/-- **The chart commutation of a map from its square with a left action** (Lemma 15.17): for an opened bimodule
map `g` of `v` and a left action `W : h ⊗ v ⟶ v` with `(1_h ⊗ g) W = W g`, the value at the unit of `g` commutes with
the chart of `W`. -/
theorem chartCommL_of_square {h v : List (Fin R.letters)} {g : R.OMap v v} (hg : R.OBimod laws g)
    (W : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩)
    (hW : ((⟨h⟩ : WordCat laws) ◁ wordRd laws g) ≫ W = W ≫ wordRd laws g) :
    ChartCommL (wordMatChart laws W) (R.wordPassC laws h) (appendEquiv R.letterDim h v) (R.unitValC laws g) := by
  have e := congrArg (wordMatChart laws) hW
  rw [wordMatChart_comp, wordMatChart_comp, wordMatChart_whiskerLeft_wordRd laws h hg,
    wordMatChart_wordRd laws hg] at e
  exact e

/-- **A middle action commutes, on the charts, with a left action on the first letter** (Lemma 15.17): for opened maps
`s : 𝟙 ⟶ X ⊗ Y`, `f : d ⊗ X ⟶ d`, `g : Y ⊗ e ⟶ e` and a left action `A : h ⊗ d ⟶ d`
commuting with `f`, the chart of the middle action `midAct s f g` commutes with the chart of the action `pairL A e`
of `h` on the first letter of `d ⊗ e`, whenever the middle action is the reading of an opened bimodule map. -/
theorem chartCommL_midAct_pairL {h d e : List (Fin R.letters)} {X Y : WordCat laws}
    (s : 𝟙_ (WordCat laws) ⟶ X ⊗ Y) (f : (⟨d⟩ : WordCat laws) ⊗ X ⟶ ⟨d⟩) (g : Y ⊗ (⟨e⟩ : WordCat laws) ⟶ ⟨e⟩)
    (A : (⟨h⟩ : WordCat laws) ⊗ (⟨d⟩ : WordCat laws) ⟶ ⟨d⟩)
    (hA : (α_ (⟨h⟩ : WordCat laws) ⟨d⟩ X).inv ≫ (A ▷ X) ≫ f = ((⟨h⟩ : WordCat laws) ◁ f) ≫ A)
    {ζ : R.OMap (d ++ e) (d ++ e)} (hζ : R.OBimod laws ζ)
    (hζm : wordRd laws ζ = Structure.midAct s f g) :
    ChartCommL (wordMatChart laws (pairL A (⟨e⟩ : WordCat laws))) (R.wordPassC laws h)
      (appendEquiv R.letterDim h (d ++ e)) (R.unitValC laws ζ) := by
  refine chartCommL_of_square laws hζ (pairL A (⟨e⟩ : WordCat laws)) ?_
  rw [hζm]
  exact Structure.midAct_leftFirst_comm s f g A hA

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
