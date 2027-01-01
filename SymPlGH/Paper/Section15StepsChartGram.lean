module

public import SymPlGH.Paper.Section15StepsTransportCharts

/-!
# Lemma 15.71 at the cells: both equations of (15.chartgram)

* `LocalCharts.chartgram`: for the charts of the pieces over the lifts of a wire cell (with snake and standard
  bends), `ch^* ch` is the projection of the whole type cut by the left end projection `p_a` of the piece, and
  `tr(ch^* ch) = d² tr(L_{p_a})`, `d` the block dimension of the type.
* `chartgram_at_cells`: **(15.chartgram) at the cells**: at every cell and record frame, at every member `e` of a
  corner, the charts of the slot pieces cut by `e` are lawful and satisfy both equations of (15.chartgram).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts


section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {C : WireCell laws} {p : ℕ}
  {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **(15.chartgram) for the charts of the pieces over the lifts of a wire cell**: `ch^* ch` is the projection of the
whole type cut by the left end projection `p_a` of the piece, and its trace is `d² tr(L_{p_a})`, `d` the block
dimension of the whole type and `L_{p_a}` the multiplication by `p_a` under the incidence of the type. -/
theorem LocalCharts.chartgram_core (hC : C.Laws) (hs : R.Snake) (hb : R.StandardBends)
    {Ch : (WireCell.lifts C).LocalCharts rd} (hCh : Ch.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a) = ocut R (Ch.leftSupp a) ((WireCell.lifts C).proj (Ch.ty a)) ∧
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a))) =
      ((WireCell.lifts C).dim (Ch.ty a) : L.K) ^ 2 *
        Matrix.trace (R.leftMul (R.prod (Ch.leftSupp a) ((WireCell.lifts C).inc (Ch.ty a)))) := by
  refine ⟨hCh.chart_adj_chart a, ?_⟩
  rw [hCh.chart_adj_chart a]
  exact C.vacua.trace_ocut_proj hs hb hC.trD (Ch.ty a) (Ch.isCentral_leftSupp hrd a)

end Generic

section Cells

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}

set_option quotPrecheck false

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWire_lawsSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "hbW" => RecordDatum.wemb_smBase_smSlotPiece (R := (Ib).datum)

set_option hygiene false in
local notation "hιW" => RecordDatum.heq_wireSmReader_smSlotPiece (Ib).laws (hWb)

set_option hygiene false in
local notation "EXE" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl e
  (tyM e he) (B.cornerType hc)

set_option hygiene false in
local notation "SCE" => RNatCell.slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXE).cut e).charts

set_option hygiene false in
local notation "ChUE" => (((EXE).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

set_option hygiene false in
local notation "WL" => WireCell.lifts B.Cw

set_option hygiene false in
local notation "RD" => wireCornerReaders (Ib) (Wb) (hWb) e

set_option maxHeartbeats 20000000 in
/-- **Lemma 15.71, (15.chartgram) at the cells**: at every cell and record frame, at every member `e` of a corner,
the charts `ch` of the slot pieces cut by `e` are lawful, `ch^* ch` is the projection of the piece cut by its left
end projection `p_a`, and `tr(ch^* ch) = d² tr(L_{p_a})`. -/
theorem chartgram_at_cells :
  ∀ (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
      ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
        (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
          (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
        (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
        (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
        (_hown : cell.OwnReadersAt Np R' X E)
        (_hrank : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
        (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
        (_hO : MatOverL X.L cell.O.res.ι)
        (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
        (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
          ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
        (hsupp : X.SupportRecord pair),
        ∃ (B : RNatCell.BentCellPremises cell Np R' X E) (Mb : _ → _ → Prop), RNatCell.MemberLaws R' X E Mb ∧
          B.MemberVacua Mb ∧
          ∀ c₀ (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC)
              (Set.range wemb)).IsAtom c₀), ∑ i, (Rb).reading i * c₀ i = 1 →
            ∃ tyM, Nonempty (RNatCell.BentCornerPartsMem B c₀ hc Mb tyM) ∧
              ∀ (_Pt : RNatCell.BentCornerPartsMem B c₀ hc Mb tyM) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e),
                (SCE).Laws ∧ ∀ a : Fin (Ib).datum.slotPieces,
                  ocomp (lawsb) (oadj (lawsb) ((SCE).chart a)) ((SCE).chart a) =
                    ocut (Rb) ((SCE).leftSupp a) ((WL).proj ((SCE).ty a)) ∧
                  Matrix.trace (atUnit ((Rb).regAlgebra (lawsb))
                      (ocomp (lawsb) (oadj (lawsb) ((SCE).chart a)) ((SCE).chart a))) =
                    ((WL).dim ((SCE).ty a) : (Ib).L.K) ^ 2 *
                      Matrix.trace ((Rb).leftMul ((Rb).prod ((SCE).leftSupp a) ((WL).inc ((SCE).ty a)))) := by
  intro C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨B, Mb, hMb, hV, hT⟩ :=
    pieceCharts_at_cells C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  refine ⟨B, Mb, hMb, hV, fun c₀ hc hζ => ?_⟩
  obtain ⟨tyM, hPt, hall⟩ := hT c₀ hc hζ
  refine ⟨tyM, hPt, fun Pt e he => ?_⟩
  obtain ⟨h1, -⟩ := hall Pt e he
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hs' : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWb)
  have hb' : (Rb).StandardBends :=
    adjoinWire_standardBends (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) (hWb)
  exact ⟨h1, fun a => LocalCharts.chartgram_core B.hC hs' hb' h1 (obimod_cutReaders hcC hrdb) a⟩

end Cells

end SymPlGH.Paper.Section15Steps
