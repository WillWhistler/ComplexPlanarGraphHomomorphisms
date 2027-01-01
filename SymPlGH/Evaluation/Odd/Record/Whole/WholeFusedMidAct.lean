module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMidAct
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole

/-!
# A middle action on a fused pair commutes with the whole turned left action (Lemma 15.17)

Lemma 15.17.

On the fused pair word `[d, dᵛ]` (the side `true`) the whole turned left action of a vacuum acts on `d` alone,
beside `dᵛ`. An opened state `s` acting in the middle by a right action `f` on `d` and a left action `g` on `dᵛ`
(`RecordDatum.omidAct`) therefore commutes, on the charts, with the whole turned left action as soon as the whole
turned action on `d` commutes with `f` (`RecordDatum.RecordVacua.chartCommL_wholeFusedLact_omidAct`): any chart
equal to the value at the unit of such a middle action satisfies the chart commutation of a factor of a slot piece.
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

namespace RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {X : RecordVacua laws}
  {d : Fin R.letters}

/-- **A middle action on `[d, dᵛ]` commutes on the charts with the whole turned left action** (Lemma 15.17): for opened
bimodule maps `s: [] → x y`, `f : d x → d`, `g : y dᵛ → dᵛ` with the whole turned
left action on `d` commuting with the reading of `f`, every chart `M` equal to the value at the unit of
`omidAct s f g` commutes with the chart of the whole turned left action on the side `true`. -/
theorem chartCommL_wholeFusedLact_omidAct (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {x y : List (Fin R.letters)}
    {s : R.OMap [] (x ++ y)} {f : R.OMap ([d] ++ x) [d]} {g : R.OMap (y ++ [R.dual d]) [R.dual d]}
    (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (hA : (α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨x⟩).inv ≫ (X.wholeTurnedR B ξ v hH ▷ (⟨x⟩ : WordCat laws)) ≫
        wordRd laws f = (X.rH v ◁ wordRd laws f) ≫ X.wholeTurnedR B ξ v hH)
    {M : Matrix (R.Reg × WordIdx R.letterDim [fusedX R d true, fusedY R d true])
      (R.Reg × WordIdx R.letterDim [fusedX R d true, fusedY R d true]) ℂ}
    (hM : R.unitValC laws (omidAct laws s f g) = M) :
    ChartCommL (wordMatChart laws (wholeFusedLact B ξ v hH true)) (R.wordPassC laws (X.host v))
      (appendEquiv R.letterDim (X.host v) [fusedX R d true, fusedY R d true]) M := by
  subst hM
  exact chartCommL_omidAct_pairL laws (h := X.host v) hs hf hg (X.wholeTurnedR B ξ v hH) hA

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
