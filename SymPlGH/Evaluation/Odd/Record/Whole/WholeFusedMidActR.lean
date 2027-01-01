module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMidAct
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartOfComm
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole

/-!
# A middle action on a fused pair commutes with the whole turned right action (Lemma 15.17)

Lemma 15.17.

The mirror of the left law. On the fused pair word `[d, dᵛ]` (the side `true`) the whole turned right action of a
vacuum acts on `dᵛ` alone, beside `d`. A middle action `midAct s f g` with a left action `g` on the second letter
commuting with a right action `A` of `h` on that letter commutes, on the charts, with `pairR d A`
(`RecordDatum.chartCommR_midAct_pairR`, from `Structure.midAct_rightSecond_comm`); for an opened state `s`
(`RecordDatum.omidAct`) this holds against the whole turned right action as soon as the whole turned action on `dᵛ`
commutes with `g` (`RecordDatum.RecordVacua.chartCommR_wholeFusedRact_omidAct`).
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

/-- **A middle action commutes, on the charts, with a right action on the second letter** (Lemma 15.17): for
`s: 𝟙 ⟶ X ⊗ Y`, `f: d ⊗ X ⟶ d`, `g: Y ⊗ e ⟶ e` and a right action `A : e ⊗ h ⟶ e` commuting
with `g`, the chart of the middle action commutes with the chart of `pairR d A`, whenever the middle action is the
reading of an opened bimodule map. -/
theorem chartCommR_midAct_pairR {h d e : List (Fin R.letters)} {X Y : WordCat laws}
    (s : 𝟙_ (WordCat laws) ⟶ X ⊗ Y) (f : (⟨d⟩ : WordCat laws) ⊗ X ⟶ ⟨d⟩) (g : Y ⊗ (⟨e⟩ : WordCat laws) ⟶ ⟨e⟩)
    (A : (⟨e⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨e⟩)
    (hA : (α_ Y (⟨e⟩ : WordCat laws) ⟨h⟩).hom ≫ (Y ◁ A) ≫ g = (g ▷ (⟨h⟩ : WordCat laws)) ≫ A)
    {ζ : R.OMap (d ++ e) (d ++ e)} (hζ : R.OBimod laws ζ)
    (hζm : wordRd laws ζ = Structure.midAct s f g) :
    ChartCommR (wordMatChart laws (pairR (⟨d⟩ : WordCat laws) A)) (appendEquiv R.letterDim (d ++ e) h)
      (R.unitValC laws ζ) := by
  refine chartCommR_of_comm laws hζ (pairR (⟨d⟩ : WordCat laws) A) ?_
  rw [hζm]
  exact Structure.midAct_rightSecond_comm s f g A hA

/-- **The opened middle action commutes, on the charts, with a right action on the second letter** (Lemma 15.17). -/
theorem chartCommR_omidAct_pairR {h d x y e : List (Fin R.letters)} {s : R.OMap [] (x ++ y)}
    {f : R.OMap (d ++ x) d} {g : R.OMap (y ++ e) e} (hs : R.OBimod laws s) (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (A : (⟨e⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨e⟩)
    (hA : (α_ (⟨y⟩ : WordCat laws) ⟨e⟩ ⟨h⟩).hom ≫ ((⟨y⟩ : WordCat laws) ◁ A) ≫ wordRd laws g =
      (wordRd laws g ▷ (⟨h⟩ : WordCat laws)) ≫ A) :
    ChartCommR (wordMatChart laws (pairR (⟨d⟩ : WordCat laws) A)) (appendEquiv R.letterDim (d ++ e) h)
      (R.unitValC laws (omidAct laws s f g)) :=
  chartCommR_midAct_pairR laws (wordRd laws s) (wordRd laws f) (wordRd laws g) A hA (obimod_omidAct hs hf hg)
    (wordRd_omidAct laws hs hf hg)

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin R.letters}

/-- **A middle action on `[d, dᵛ]` commutes on the charts with the whole turned right action** (Lemma 15.17): for opened
bimodule maps `s: [] → x y`, `f : d x → d`, `g : y dᵛ → dᵛ` with the whole turned
right action on `dᵛ` commuting with the reading of `g`, every chart `M` equal to the value at the unit of
`omidAct s f g` commutes with the chart of the whole turned right action on the side `true`. -/
theorem chartCommR_wholeFusedRact_omidAct (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {x y : List (Fin R.letters)}
    {s : R.OMap [] (x ++ y)} {f : R.OMap ([d] ++ x) [d]} {g : R.OMap (y ++ [R.dual d]) [R.dual d]}
    (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (hA : (α_ (⟨y⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫
        ((⟨y⟩ : WordCat laws) ◁ X.wholeTurnedL B ξ v hH) ≫ wordRd laws g =
      (wordRd laws g ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH)
    {M : Matrix (R.Reg × WordIdx R.letterDim [fusedX R d true, fusedY R d true])
      (R.Reg × WordIdx R.letterDim [fusedX R d true, fusedY R d true]) ℂ}
    (hM : R.unitValC laws (omidAct laws s f g) = M) :
    ChartCommR (wordMatChart laws (wholeFusedRact B ξ v hH true))
      (appendEquiv R.letterDim [fusedX R d true, fusedY R d true] (X.host v)) M := by
  subst hM
  exact chartCommR_omidAct_pairR laws (h := X.host v) hs hf hg (X.wholeTurnedL B ξ v hH) hA

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
