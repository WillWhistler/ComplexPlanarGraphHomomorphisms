module

public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse

/-!
# The transport laws between the atoms

See Section 15.

From the laws of the whole lifts, of the local charts and of the readers, with the snake: along a word of pieces
from an atom `e` reaching an atom `k`, the inverse transport of a neutral map at `e` is neutral and the two
transports are inverse on the neutral maps at the two atoms (`neutralMap_transportPathInv`,
`transportPathInv_transportPath`, `transportPath_transportPathInv`); the transport preserves composition, tensor
product and adjoint (`transportPath_ocomp`, `transportPath_otensor`, `transportPath_oadj`) and carries the range
projections, products, units and crossings cut at `k` to those cut at `e` (`transportPath_projWord`,
`transportPath_mul`, `transportPath_unit`, `transportPath_cross`).

* `WholeLifts.atomTransport_of`: the transport laws between the atoms (`AtomTransport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}

/-- **The transport laws between the atoms** (Section 15): from the laws of the whole lifts, of the
charts and of the readers, and the snake. -/
theorem atomTransport_of (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (hra : ∀ a, oadj laws (rd₀ a) = rd₀ a) (snake : R.Snake) :
    AtomTransport S Ch where
  neutral_inv hek _ _ _ hg := LocalCharts.neutralMap_transportPathInv hC hW snake hR hrb hri hra hek hg
  inv_transport hek _ _ _ hf := LocalCharts.transportPathInv_transportPath hC hW snake hR hrb hri hra hek hf
  transport_inv hek _ _ _ hg := LocalCharts.transportPath_transportPathInv hC hW snake hR hrb hri hra hek hg
  ocomp hek _ _ _ _ _ hf hg := LocalCharts.transportPath_ocomp hC hW snake hR hrb hri hra hek hf hg
  otensor hek _ _ _ _ _ _ hf hg := LocalCharts.transportPath_otensor hC hW snake hR hrb hri hra hek hf hg
  oadj hek _ _ _ hf := LocalCharts.transportPath_oadj hC hW snake hR hrb hri hra hek hf
  projWord hek U := LocalCharts.transportPath_projWord hC hW snake hR hrb hri hra hek U
  mul hek t := LocalCharts.transportPath_mul hC hW snake hR hrb hri hra hek t
  unit hek t := LocalCharts.transportPath_unit hC hW snake hR hrb hri hra hek t
  symm hek t t' := LocalCharts.transportPath_cross hC hW snake hR hrb hri hra hek t t'

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
