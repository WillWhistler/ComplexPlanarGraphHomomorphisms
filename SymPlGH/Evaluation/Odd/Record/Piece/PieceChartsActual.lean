module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartsTransport

/-!
# Actual charts along a map of the pieces, and charts cut by a central element

Lemmas 13.28 and 15.17.

The whole lifts with the readers and charts of a family of pieces are actual on every family restricted along a map
of the pieces (`WholeLifts.Actual.restrict`) and along equal letters with equal readers
(`WholeLifts.Actual.congrBase`). Charts of the readers cut by `c` with the types of charts of the uncut readers and the
cuts of their charts by `c` are those charts cut by `c` (`WholeLifts.LocalCharts.eq_cutBy`), and the cut commutes with
both restrictions (`WholeLifts.LocalCharts.cutBy_restrict`, `WholeLifts.LocalCharts.cutBy_congrBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p p' : ℕ}
  {base' : Fin p' → Fin R.letters} {rd' : R.PieceReaders base'}

/-- **The whole lifts are actual with the charts restricted along a map of the pieces.** -/
theorem Actual.restrict {Ch : W.LocalCharts rd'} (h : W.Actual CL X Ch) (ι : Fin p → Fin p') :
    W.Actual CL X (Ch.restrict ι) where
  proj := h.proj
  mul := h.mul
  mul_adj := h.mul_adj
  unit := h.unit
  unit_adj := h.unit_adj
  pass := h.pass
  pass_adj := h.pass_adj
  cross := h.cross
  cross_adj := h.cross_adj
  reader a := h.reader (ι a)
  chart a := h.chart (ι a)
  chart_adj a := h.chart_adj (ι a)

/-- **The charts cut by a central element**: the types of the charts, and the charts cut by `c`, as charts of the cut
readers. -/
def LocalCharts.cutBy (Ch : W.LocalCharts rd') (c : R.Reg → L.K) : W.LocalCharts (fun a => ocut R c (rd' a)) :=
  ⟨Ch.ty, fun a => ocut R c (Ch.chart a)⟩

/-- **Charts of the cut readers with the types of charts of the readers and their charts cut by `c` are those charts
cut by `c`.** -/
theorem LocalCharts.eq_cutBy {c : R.Reg → L.K} {Ch : W.LocalCharts (fun a => ocut R c (rd' a))}
    {Ch' : W.LocalCharts rd'} (hty : Ch.ty = Ch'.ty) (hch : ∀ a, HEq (Ch.chart a) (ocut R c (Ch'.chart a))) :
    Ch = Ch'.cutBy c := by
  obtain ⟨ty, ch⟩ := Ch
  obtain ⟨ty', ch'⟩ := Ch'
  dsimp only at hty hch
  subst hty
  exact congrArg _ (funext fun a => eq_of_heq (hch a))

variable {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {base₁ : Fin p → Fin R.letters}
  {rd₁ : R.PieceReaders base₁}

/-- **The whole lifts are actual with the charts along equal letters of the pieces with equal readers.** -/
theorem Actual.congrBase (hb : base₁ = base) (hrd : HEq rd₁ rd) {Ch : W.LocalCharts rd₁} (h : W.Actual CL X Ch) :
    W.Actual CL X (Ch.congrBase hb hrd) := by
  subst hb
  cases eq_of_heq hrd
  exact h

/-- **The cut charts move along equal letters of the pieces with equal readers** as the moved charts cut. -/
theorem LocalCharts.cutBy_congrBase (hb : base₁ = base) (hrd : HEq rd₁ rd) (Ch : W.LocalCharts rd₁)
    (c : R.Reg → L.K) : (Ch.cutBy c).congrBase hb (heq_cutReaders hb hrd c) = (Ch.congrBase hb hrd).cutBy c := by
  subst hb
  cases eq_of_heq hrd
  rfl

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
