module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts

/-!
# The cut of a left-linear map by a central element

A cut by a central element of a map commuting with the left action of the reference commutes with it
(`leftLinear_ocut_central`): the map is the extension of its value at the unit, and the cut of an extension is the
extension of the cut value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A cut of a left-linear map by a central element is left-linear.** -/
theorem leftLinear_ocut_central (laws : R.Laws) {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    {f : R.OMap u v} (hf : R.LeftLinear f) : R.LeftLinear (ocut R z f) := by
  rw [R.eq_leftExtend_atUnit laws hf, ocut_leftExtend laws hz]
  exact R.leftLinear_leftExtend laws _

end SymPlGH.Evaluation.Odd.Record
