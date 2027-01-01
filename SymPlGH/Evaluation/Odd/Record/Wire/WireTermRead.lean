module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect

/-!
# The readers fix the images of the read tree states

Lemmas 15.17 and 15.24 (the wire
letters adjoined to the datum, the old letters unchanged).

The readers of the pieces selected on a tree state read on every letter fix its term
(`VerificationData.readerWord_termOf_readAll`). Read in `R⁺ = R.adjoinWire W`, with the readers of `R⁺` on the
embedded pieces those of `R`, the readers of the pieces that `wembSel` selects on the image of a read tree state fix
the term of the image (`readerWord_termOf_wembExpr_readAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr IsFlatTreeState readAll)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- The reading in `R⁺` of a recast opened map is the recast reading. -/
theorem adjoinWire_map_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    adjoinWireMap W u' v' (ocast R hu hv f) =
      ocast (R.adjoinWire W) (congrArg (List.map wemb) hu) (congrArg (List.map wemb) hv) (adjoinWireMap W u v f) := by
  subst hu hv
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
