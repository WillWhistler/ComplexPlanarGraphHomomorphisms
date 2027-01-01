module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTransportLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAtRoot
public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum

/-!
# The transport laws and the trace law at the readers cut by a corner

See Section 15.

* `WholeLifts.atomTransport_of_cut`: the transport laws between the atoms (`AtomTransport`) when the readers of the
  charts are those of the verification data cut by a central self-adjoint idempotent `c₀`
  (`WholeLifts.atomTransport_of`, the cut readers being self-adjoint idempotent bimodule maps).
* `WireCell.trace_ocut_proj_wholeLiftsAtRoot`: for the whole lifts at the root of a cell over the datum extended by
  wire letters with their laws, a central `p` below the incidence of a whole type cuts its range projection to the
  trace `dim² tr L_p`; the snake and standard bends of the extended datum come from those of the datum
  (`adjoinWire_snake`, `adjoinWire_standardBends`), and the trace is `WireCell.trace_ocut_proj_of_le`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WholeLifts

variable {W : R.WholeLifts laws} {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}

/-- **The transport laws between the atoms at the readers cut by a corner** (Section 15): the readers
of the charts being those of the verification data cut by a central self-adjoint idempotent `c₀`, from the laws of
the whole lifts, of the charts and of the readers, and the snake. -/
theorem atomTransport_of_cut {c₀ : R.Reg → L.K} (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd₀)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀s : R.star c₀ = c₀) (snake : R.Snake) : AtomTransport S Ch := by
  have hrd' : rd₀ = cutReaders R c₀ S.reader := funext hrd
  subst hrd'
  exact atomTransport_of hW hC hR (obimod_cutReaders hc₀ S.obimod_reader)
    (cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem)
    (cutReaders_adj hc₀ S.obimod_reader hc₀s S.oadj_reader) snake

end WholeLifts

namespace WireCell

variable {Wl : R.WireLetters}

end WireCell

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
