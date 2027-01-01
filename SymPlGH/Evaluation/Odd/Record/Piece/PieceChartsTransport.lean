module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsGens

/-!
# Local charts along a family of pieces and along equal readers

Lemma 15.17 (the local charts of the pieces, the readers passing the whole types, the reach),
Section 15 (the pieces of the reach: the slot pieces and their genuine duals), Lemma 17.24.

The local charts of the pieces, their laws, the laws of the readers, the whole lifts realized physically with the
charts and the reach are statements piece by piece. So they restrict along any map of the pieces
(`LocalCharts.restrict`, `LocalCharts.restrict_laws`, `ReaderLaws.restrict`, `PhysicalWhole.restrict`,
`reach_restrict`), the readers
of the restricted family being the readers at the images, and they move along an equality of the letters of the pieces
with equal readers (`LocalCharts.congrBase`, `LocalCharts.congrBase_laws`, `ReaderLaws.congrBase`,
`PhysicalWhole.congrBase`, `reach_congrBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {p p' : ℕ}
  {base' : Fin p' → Fin R.letters} {rd' : R.PieceReaders base'}

/-- **The local charts restricted along a map of the pieces.** -/
def LocalCharts.restrict (Ch : W.LocalCharts rd') (ι : Fin p → Fin p') : W.LocalCharts (fun a => rd' (ι a)) :=
  ⟨fun a => Ch.ty (ι a), fun a => Ch.chart (ι a)⟩

/-- **The laws of the local charts restrict along a map of the pieces.** -/
theorem LocalCharts.restrict_laws {Ch : W.LocalCharts rd'} (h : Ch.Laws) (ι : Fin p → Fin p') :
    (Ch.restrict ι).Laws where
  obimod_chart a := h.obimod_chart (ι a)
  chart_proj a := h.chart_proj (ι a)
  corner_chart a := h.corner_chart (ι a)
  chart_mul a := h.chart_mul (ι a)
  chart_unit a := h.chart_unit (ι a)
  chart_pass a t := h.chart_pass (ι a) t
  chart_adj_chart a := h.chart_adj_chart (ι a)
  chart_chart_adj a := h.chart_chart_adj (ι a)
  leftSupp_idem a := h.leftSupp_idem (ι a)
  rightSupp_idem a := h.rightSupp_idem (ι a)

/-- **The laws of the readers restrict along a map of the pieces.** -/
theorem ReaderLaws.restrict (h : W.ReaderLaws rd') (ι : Fin p → Fin p') : W.ReaderLaws (fun a => rd' (ι a)) where
  pass_reader t a := h.pass_reader t (ι a)
  pass_mateReader t a := h.pass_mateReader t (ι a)

/-- **The whole lifts realized physically with the charts restrict along a map of the pieces.** -/
theorem PhysicalWhole.restrict {q : ℕ} {PF : PhysicalFrame R q} {Ch : W.LocalCharts rd'}
    (h : W.PhysicalWhole Ch PF) (ι : Fin p → Fin p') : W.PhysicalWhole (Ch.restrict ι) PF where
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

/-- **The reach restricts along a map of the pieces**: the reach of a restricted reader is that of the reader. -/
theorem reach_restrict (h : ∀ (a : Fin p') (e : W.Atom), ocut R e.1 (rd' a) ≠ 0 → W.reach rd' a e ≠ none)
    (ι : Fin p → Fin p') :
    ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd' (ι a)) ≠ 0 → W.reach (fun a => rd' (ι a)) a e ≠ none :=
  fun a e => h (ι a) e

variable {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {base₁ : Fin p → Fin R.letters}
  {rd₁ : R.PieceReaders base₁}

/-- **The local charts along equal letters of the pieces with equal readers.** -/
def LocalCharts.congrBase (hb : base₁ = base) (hrd : HEq rd₁ rd) (Ch : W.LocalCharts rd₁) : W.LocalCharts rd := by
  subst hb
  exact (eq_of_heq hrd) ▸ Ch

/-- Transporting local charts along equal bases and readers keeps their types. -/
theorem LocalCharts.congrBase_ty (hb : base₁ = base) (hrd : HEq rd₁ rd) (Ch : W.LocalCharts rd₁) :
    (Ch.congrBase hb hrd).ty = Ch.ty := by
  subst hb
  cases eq_of_heq hrd
  rfl

/-- Transporting local charts along equal bases and readers preserves their laws. -/
theorem LocalCharts.congrBase_laws (hb : base₁ = base) (hrd : HEq rd₁ rd) {Ch : W.LocalCharts rd₁} (h : Ch.Laws) :
    (Ch.congrBase hb hrd).Laws := by
  subst hb
  cases eq_of_heq hrd
  exact h

/-- The reader laws are preserved along equal bases and readers. -/
theorem ReaderLaws.congrBase (hb : base₁ = base) (hrd : HEq rd₁ rd) (h : W.ReaderLaws rd₁) : W.ReaderLaws rd := by
  subst hb
  cases eq_of_heq hrd
  exact h

/-- Physical whole data are preserved along equal bases and readers. -/
theorem PhysicalWhole.congrBase {q : ℕ} {PF : PhysicalFrame R q} (hb : base₁ = base) (hrd : HEq rd₁ rd)
    {Ch : W.LocalCharts rd₁} (h : W.PhysicalWhole Ch PF) : W.PhysicalWhole (Ch.congrBase hb hrd) PF := by
  subst hb
  cases eq_of_heq hrd
  exact h

/-- **The reach moves along equal letters of the pieces with equal readers.** -/
theorem reach_congrBase (hb : base₁ = base) (hrd : HEq rd₁ rd)
    (h : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd₁ a) ≠ 0 → W.reach rd₁ a e ≠ none) :
    ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none := by
  subst hb
  cases eq_of_heq hrd
  exact h

/-- **Cut readers are equal when the readers are.** -/
theorem heq_cutReaders (hb : base₁ = base) (hrd : HEq rd₁ rd) (c : R.Reg → L.K) :
    HEq (fun a => ocut R c (rd₁ a)) (fun a => ocut R c (rd a)) := by
  subst hb
  cases eq_of_heq hrd
  rfl

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
