module

public import SymPlGH.Evaluation.Odd.Record.EntryBentFrame
public import SymPlGH.Evaluation.Odd.Record.LocalChartReach
public import SymPlGH.Evaluation.Odd.Record.PhysExterior
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCharts
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftLetters
public import SymPlGH.Evaluation.Odd.Record.PhysAtomCut
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartsTransport
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The charts at a corner of the bend datum from two exterior actions

Lemma 15.17 (the two exterior actions and the product chart), Lemma 15.16 (central cuts: the cut
readers pass the vacua), Lemma 15.17 (the powers rule, the Grams of the readers),
Lemma 15.17 (a live reader reaches an atom), Lemma 15.17 (the readers of the slot pieces and their mates),
Lemma 17.24 (maps realized in the frame), Lemmas 15.19 and 15.24.

At a corner atom `c₀` of the bend datum with the wire, two exterior actions `Ea` of the vacua of the cell on the readers
of a family of pieces (the slot pieces and their genuine duals), cut by `c₀`, give the local charts of the cut readers
(`(Ea.cut c₀).charts`) with their laws
(`ExteriorActions.cut_charts_laws`). The powers rule for the cut charts is the cut of the powers rule for the uncut
charts (`hpow_ocut`), which holds since the uncut charts are generators physical at the frame
(`WholeLifts.hpow_of_chart`, `ExteriorActions.physicalGens_charts`). The cut readers pass the vacua
(`RecordVacua.readers_cutReaders`), so the whole lifts carry them (`RecordVacua.wholeLifts_readerLaws`); with their
mates in the family they reach an atom from every atom at which they are live (`WholeLifts.reach_cutReaders_of_mates`).
The leg generators are those of the whole lifts with the uncut charts and the vacuum leg generators, physical at the
frame (`ExteriorActions.physicalGens_charts`), over which the whole lifts are actual (`actual_gens_sup`). The charts
restrict to the slot pieces of the family (`RNatCell.slotCharts`). They are the corner inputs of
the route at the bend datum but the bound and the block densities (`RNatCell.BentCornerInputs.ofExterior`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

namespace RecordDatum.WireCell

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The square root of the block dimension of a lawful cell is nonzero**: its complex image is the positive square
root of the positive block dimension. -/
theorem root_ne_zero {C : WireCell laws} (hC : C.Laws) (v : C.V) : C.root ≠ 0 := by
  intro h0
  have hb : (0 : ℝ) < C.dB := Nat.cast_pos.mpr ((record_laws hC).b_pos v)
  have h := C.root_spec
  rw [h0, map_zero] at h
  have hs : (0 : ℝ) < Real.sqrt (C.dB : ℝ) := Real.sqrt_pos.mpr hb
  exact hs.ne' (Complex.ofReal_eq_zero.mp h.symm)

end RecordDatum.WireCell

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc Notation.Rb Notation.lawsb Notation.rdS

/-- **The local charts at the slot readers from charts of a family of pieces containing them** (Section 15):
the charts of the family restricted along a map `ι` of the slot pieces into it whose letters and readers are those of
the slot pieces. -/
def slotCharts {Cw : WireCell (lawsb)} {p' : ℕ} {baseM : Fin p' → Fin (Rb).letters} {rdM : (Rb).PieceReaders baseM}
    (ι : Fin (Ib).datum.slotPieces → Fin p') (hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase)
    (hrdι : HEq (fun a => rdM (ι a)) (rdS)) (c₀ : (Rb).Reg → (Ib).L.K)
    (Ch : (WireCell.lifts Cw).LocalCharts (fun a => ocut (Rb) c₀ (rdM a))) :
    (WireCell.lifts Cw).LocalCharts (wireCornerReaders (Ib) (Wb) (hWb) c₀) :=
  let _ : N.Placement := Np
  (Ch.restrict ι).congrBase hbase (heq_cutReaders hbase hrdι c₀)

include rd hδ in
/-- **The corner inputs at the bend datum from two exterior actions on a family of pieces**
(Lemmas 13.28, 15.16 and 15.17, Theorem 15.20): at an atom `c₀` of the scalars of the whole lifts of a lawful cell
passing the embedded letters, a family of pieces over embedded letters with idempotent self-adjoint bimodule readers
containing the slot pieces through `ι` (the slot pieces and their genuine duals), whose cut readers have their mates
among them; vacua `Y` of the cell with their laws, the vacua passing the readers of the family and `c₀` passing the
projection of every vacuum, the vacua realized physically at the frame; two exterior actions `Ea` on the readers of the
family realized physically with their adjoints, the right action landing in the reader, the cut actions lawful, `c₀`
below the incidences of the types of `Ea`, the cups of the letters and the readers of the family realized physically,
the Grams of the cut readers: the charts `(Ea.cut c₀).charts` of the family restricted to the slot pieces
(`slotCharts`); the generators of the whole lifts with the uncut charts and the vacuum leg generators,
physical at the frame (`physicalGens_charts`), over which the whole lifts are actual (`actual_gens_sup`); the bound
and the block densities at these charts. -/
def BentCornerInputs.ofExterior {Cw : WireCell (lawsb)} (hC : Cw.Laws)
    {hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a ∧ (Rb).star a = a} {c₀ : (Rb).Reg → (Ib).L.K}
    (hc₀ : ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀)
    {p' : ℕ} {baseM : Fin p' → Fin (Rb).letters} (rdM : (Rb).PieceReaders baseM)
    (hrdb : ∀ a, (Rb).OBimod (lawsb) (rdM a)) (hri : ∀ a, ocomp (lawsb) (rdM a) (rdM a) = rdM a)
    (hra : ∀ a, oadj (lawsb) (rdM a) = rdM a) (hls : ∀ a, baseM a ∈ Set.range wemb)
    (ι : Fin (Ib).datum.slotPieces → Fin p') (hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase)
    (hrdι : HEq (fun a => rdM (ι a)) (rdS))
    (hmate : ∀ k : (WireCell.lifts Cw).Atom, (Rb).prod k.1 c₀ = k.1 → ∀ a, ∃ (a' : Fin p')
      (hb : baseM a' = (Rb).dual (baseM a)),
      ocut (Rb) k.1 (cutReaders (Rb) c₀ rdM a') = ocut (Rb) k.1 (ocast (Rb) (congrArg (fun x => [x]) hb).symm
        (congrArg (fun x => [x]) hb).symm (mateLetter (lawsb) (baseM a) (cutReaders (Rb) c₀ rdM a))))
    (Y : Cw.vacua.Vacua) (hY : Y.Laws) (hrdV : Cw.vacua.Readers rdM)
    (hcV : ∀ v, ocut (Rb) c₀ (Cw.vacua.e v) = rcut (lawsb) c₀ (Cw.vacua.e v))
    (hPV : Cw.vacua.PhysVacua (PFB)) (Ea : Cw.vacua.ExteriorActions rdM)
    (hl : ∀ a, OPhys (lawsb) (PFB) (Ea.lact a)) (hr : ∀ a, OPhys (lawsb) (PFB) (Ea.ract a))
    (hrr : ∀ a, ocomp (lawsb) (rdM a) (Ea.ract a) = Ea.ract a) (hE : (Ea.cut c₀).Laws)
    (hinc : ∀ a, (Rb).prod c₀ ((WireCell.lifts Cw).inc (Ea.ty a)) = c₀)
    (hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseM a))) (hrd : ∀ a, OPhys (lawsb) (PFB) (rdM a))
    {pa qa : Fin p' → (Rb).Reg → (Ib).L.K} (hpc : ∀ a, (Rb).IsCentral (pa a))
    (hpp : ∀ a, (Rb).prod (pa a) (pa a) = pa a) (hqq : ∀ a, (Rb).prod (qa a) (qa a) = qa a)
    (hpb : ∀ a, (Rb).prod c₀ (pa a) = pa a)
    (hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a)) = (Cw.vacua.b (Ea.ty a).1 : (Ib).L.K) • pa a)
    (hq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
        (oadj (lawsb) (pieceCap (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a))) =
      (Cw.vacua.b (Ea.ty a).1 : (Ib).L.K) • qa a)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (bound : ℕ)
    (hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts Cw).Atom, (WireCell.lifts Cw).AtomReading
        (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts).ty
        ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts).ty) par e)
      (hρT : ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
      (T : (WireCell.lifts Cw).StoredTable (CLB)
        (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts Ea.toLocalActions.charts (qB)) (Cw.vacua.VacGen (qB)))
        (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts)
        ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts).ty) (fun _ => par) ρT
        bound
        fun e => (Rb).prod e.1 c₀ = e.1)
      (e : (WireCell.lifts Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
      AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T)
        (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts) c₀
        (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
        (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)) :
    BentCornerInputs cell Np R' X E Cw hC hmin c₀ :=
  have hX := WireCell.record_laws hC
  have hcC : (Rb).IsCentral c₀ := hc₀.1.1.1
  have hcs : (Rb).star c₀ = c₀ := hc₀.2.1
  have hcc : (Rb).prod c₀ c₀ = c₀ := hc₀.2.2.1
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false)
  have hb : ∀ v, Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero hC v
  have hrdc : Cw.vacua.Readers (fun a => ocut (Rb) c₀ (rdM a)) :=
    RecordVacua.readers_cutReaders hX hcC hcV hrdV hrdb
  have hRM : (WireCell.lifts Cw).ReaderLaws (cutReaders (Rb) c₀ rdM) :=
    RecordVacua.wholeLifts_readerLaws hY _ (fun a => obimod_ocut hcC (hrdb a)) hrdc
  have hl' : ∀ a, (Rb).OBimod (lawsb) (Ea.lact a) := fun a => (hl a).1
  have hr' : ∀ a, (Rb).OBimod (lawsb) (Ea.ract a) := fun a => (hr a).1
  have hXg : PhysicalGens (PFB) (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts Ea.toLocalActions.charts (qB))
      (Cw.vacua.VacGen (qB))) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 hPV hb hl hr hcup (fun a => (hrd a).2.1)
  have hAg := actual_gens_sup Cw.vacua.wholeLifts Ea.toLocalActions.charts (CLB) (Cw.vacua.VacGen (qB))
  have hpow := fun a => hpow_ocut (lawsb) hcC hcs hcc (RecordVacua.ExteriorActions.obimod_chart_of_actions hl' hr' a)
    (Cw.vacua.wholeLifts.hpow_of_chart Ea.toLocalActions.charts (fun a => hAg.chart a) (fun a => hAg.chart_adj a)
      hparts.1 hparts.2.1 hparts.2.2 hXg a)
  have hCh : (Ea.cut c₀).charts.Laws :=
    RecordVacua.ExteriorActions.cut_charts_laws hX hC.cupCap hcC hcs hcc hinc hrdb hri hra hl' hr' hrr hrdc hE hsnake
      hbends (fun v i => hC.trD v i) hpow hpc hpp hqq hpb hp hq
  have hreachM := reach_cutReaders_of_mates (WireCell.lifts_laws hC) hsnake hc₀ hls hRM
    (fun a => obimod_ocut hcC (hrdb a)) hCh hmate
  have hcut := heq_cutReaders hbase hrdι c₀
  ⟨slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts,
    LocalCharts.congrBase_laws hbase hcut (LocalCharts.restrict_laws hCh ι),
    ReaderLaws.congrBase hbase hcut (ReaderLaws.restrict hRM ι),
    reach_congrBase hbase hcut (reach_restrict hreachM ι),
    fun a => by
      show (Rb).prod c₀ ((WireCell.lifts Cw).inc ((((Ea.cut c₀).charts.restrict ι).congrBase hbase hcut).ty a)) =
        c₀
      rw [LocalCharts.congrBase_ty]
      exact hinc (ι a),
    _, hXg, _, _, _, Ea.toLocalActions.charts, hAg,
    bound, hden⟩

include rd hδ in
/-- **The corner inputs at a member from two exterior actions on a family of pieces** (Section 15):
as `BentCornerInputs.ofExterior`, at a central self-adjoint idempotent `c₀` (a member below a corner) in place of an
atom passing the letters; the cut readers passing the vacua are given at the member, and they reach an atom from every
atom at which they are live by their lawful charts (`LocalCharts.reach_live_cut_of_chart`, Lemma 15.17). -/
def BentCornerInputs.ofExteriorAt {Cw : WireCell (lawsb)} (hC : Cw.Laws)
    {hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a ∧ (Rb).star a = a} {c₀ : (Rb).Reg → (Ib).L.K}
    (hcC : (Rb).IsCentral c₀) (hcs : (Rb).star c₀ = c₀) (hcc : (Rb).prod c₀ c₀ = c₀)
    {p' : ℕ} {baseM : Fin p' → Fin (Rb).letters} (rdM : (Rb).PieceReaders baseM)
    (hrdb : ∀ a, (Rb).OBimod (lawsb) (rdM a)) (hri : ∀ a, ocomp (lawsb) (rdM a) (rdM a) = rdM a)
    (hra : ∀ a, oadj (lawsb) (rdM a) = rdM a)
    (ι : Fin (Ib).datum.slotPieces → Fin p') (hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase)
    (hrdι : HEq (fun a => rdM (ι a)) (rdS))
    (Y : Cw.vacua.Vacua) (hY : Y.Laws) (hrdc : Cw.vacua.Readers (fun a => ocut (Rb) c₀ (rdM a)))
    (hPV : Cw.vacua.PhysVacua (PFB)) (Ea : Cw.vacua.ExteriorActions rdM)
    (hl : ∀ a, OPhys (lawsb) (PFB) (Ea.lact a)) (hr : ∀ a, OPhys (lawsb) (PFB) (Ea.ract a))
    (hrr : ∀ a, ocomp (lawsb) (rdM a) (Ea.ract a) = Ea.ract a) (hE : (Ea.cut c₀).Laws)
    (hinc : ∀ a, (Rb).prod c₀ ((WireCell.lifts Cw).inc (Ea.ty a)) = c₀)
    (hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseM a))) (hrd : ∀ a, OPhys (lawsb) (PFB) (rdM a))
    {pa qa : Fin p' → (Rb).Reg → (Ib).L.K} (hpc : ∀ a, (Rb).IsCentral (pa a))
    (hpp : ∀ a, (Rb).prod (pa a) (pa a) = pa a) (hqq : ∀ a, (Rb).prod (qa a) (qa a) = qa a)
    (hpb : ∀ a, (Rb).prod c₀ (pa a) = pa a)
    (hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a)) = (Cw.vacua.b (Ea.ty a).1 : (Ib).L.K) • pa a)
    (hq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
        (oadj (lawsb) (pieceCap (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a))) =
      (Cw.vacua.b (Ea.ty a).1 : (Ib).L.K) • qa a)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (bound : ℕ)
    (hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts Cw).Atom, (WireCell.lifts Cw).AtomReading
        (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts).ty
        ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts).ty) par e)
      (hρT : ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
      (T : (WireCell.lifts Cw).StoredTable (CLB)
        (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts Ea.toLocalActions.charts (qB)) (Cw.vacua.VacGen (qB)))
        (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts)
        ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts).ty) (fun _ => par) ρT
        bound
        fun e => (Rb).prod e.1 c₀ = e.1)
      (e : (WireCell.lifts Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
      AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T)
        (slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts) c₀
        (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
        (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)) :
    BentCornerInputs cell Np R' X E Cw hC hmin c₀ :=
  have hX := WireCell.record_laws hC
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false)
  have hb : ∀ v, Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero hC v
  have hRM : (WireCell.lifts Cw).ReaderLaws (cutReaders (Rb) c₀ rdM) :=
    RecordVacua.wholeLifts_readerLaws hY _ (fun a => obimod_ocut hcC (hrdb a)) hrdc
  have hl' : ∀ a, (Rb).OBimod (lawsb) (Ea.lact a) := fun a => (hl a).1
  have hr' : ∀ a, (Rb).OBimod (lawsb) (Ea.ract a) := fun a => (hr a).1
  have hXg : PhysicalGens (PFB) (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts Ea.toLocalActions.charts (qB))
      (Cw.vacua.VacGen (qB))) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 hPV hb hl hr hcup (fun a => (hrd a).2.1)
  have hAg := actual_gens_sup Cw.vacua.wholeLifts Ea.toLocalActions.charts (CLB) (Cw.vacua.VacGen (qB))
  have hpow := fun a => hpow_ocut (lawsb) hcC hcs hcc (RecordVacua.ExteriorActions.obimod_chart_of_actions hl' hr' a)
    (Cw.vacua.wholeLifts.hpow_of_chart Ea.toLocalActions.charts (fun a => hAg.chart a) (fun a => hAg.chart_adj a)
      hparts.1 hparts.2.1 hparts.2.2 hXg a)
  have hCh : (Ea.cut c₀).charts.Laws :=
    RecordVacua.ExteriorActions.cut_charts_laws hX hC.cupCap hcC hcs hcc hinc hrdb hri hra hl' hr' hrr hrdc hE hsnake
      hbends (fun v i => hC.trD v i) hpow hpc hpp hqq hpb hp hq
  have hreachM := RecordDatum.WholeLifts.LocalCharts.reach_live_cut_of_chart hcC hcc (WireCell.lifts_laws hC) hsnake
    hbends hrdb hri hra hCh hRM
  have hcut := heq_cutReaders hbase hrdι c₀
  ⟨slotCharts Np R' X E ι hbase hrdι c₀ (Ea.cut c₀).charts,
    LocalCharts.congrBase_laws hbase hcut (LocalCharts.restrict_laws hCh ι),
    ReaderLaws.congrBase hbase hcut (ReaderLaws.restrict hRM ι),
    reach_congrBase hbase hcut (reach_restrict hreachM ι),
    fun a => by
      show (Rb).prod c₀ ((WireCell.lifts Cw).inc ((((Ea.cut c₀).charts.restrict ι).congrBase hbase hcut).ty a)) =
        c₀
      rw [LocalCharts.congrBase_ty]
      exact hinc (ι a),
    _, hXg, _, _, _, Ea.toLocalActions.charts, hAg,
    bound, hden⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
