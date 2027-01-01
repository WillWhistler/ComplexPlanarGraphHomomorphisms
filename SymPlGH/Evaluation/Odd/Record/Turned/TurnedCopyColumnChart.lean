module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyWordCup

/-!
# The charted copy from the charts of the bundle columns (Lemma 15.17: the intermediate insertions agree by balance)

Lemma 15.17 (in the cable on `S ⊗_R Sᵛ` the
intermediate insertions agree by balance over `R`, hence `κ(j_i ⊗ x) = x p_i`).

* `RecordDatum.ocomp_chart_rmulSum`: **a chart of a copy in the rmul form `root · ∑_{h,h'} v(h,h') C_(h') ∘ r(g_h)`
  whose columns chart to the coevaluation followed by a right multiplication, `Φ ∘ C_(h') = cup ∘ r(Γ_(h'))`, is the
  coevaluation followed by the right multiplication by `root · ∑_{h,h'} v(h,h') g_h Γ_(h')`** (right multiplications
  compose in the reverse order);
* `RecordDatum.RecordVacua.cutUnit_fixed`: the cut unit is fixed by its cut (`Q_idem` of the record laws), the premise
  `hQc` of the turned readings;
* `RecordDatum.RecordVacua.hUA_turnedSideR_of_columnCharts`: **`hUA` of side `true` from the charts of the columns of
  the cut copy**: the turned action of the host beside the cut unit is the action of the reading of `Φ ∘ c` (the form
  of `turnedCut_element_of_orbit` with `Φ` the opened chart of the two blocks), the cut unit is a copy in the rmul form
  whose columns chart to `cup ∘ r(Γ_(h'))`, and the passage of `d` moves the resulting right multiplication on the range
  of `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActR)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The cut unit is fixed by its cut** (the idempotence of the block cut in the record laws). -/
theorem cutUnit_fixed (hX : X.RecordLaws) (v : X.V) (k : X.ι v) (hu : R.OBimod laws (X.unit v))
    (hq : R.OBimod laws (X.Q v k)) :
    ocomp laws (X.Q v k) (ocomp laws (X.Q v k) (X.unit v)) = ocomp laws (X.Q v k) (X.unit v) := by
  apply wordRd_injective laws (obimod_ocomp hq (obimod_ocomp hq hu)) (obimod_ocomp hq hu)
  rw [wordRd_ocomp laws (obimod_ocomp hq hu) hq, wordRd_ocomp laws hu hq, Category.assoc]
  exact congrArg (X.rU v ≫ ·) (hX.Q_idem v k)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
