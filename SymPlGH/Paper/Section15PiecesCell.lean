module

public import SymPlGH.Paper.Section15PieceAtoms
public import SymPlGH.Paper.Section15PieceTransportWhole
public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartSlot

/-!
# The transport of minimal available projections through a whole piece at a cell

At a cell of the bend datum let `Θ` be the projection of a piece (a slot piece or its mate).

* `BentCellPremises.wholeTransport_right_of_charts`: if the piece has, at every candidate `e c₀` of a
  reading atom `c₀` and a minimal available `e`, the chart of the paper's Step 9 (`e c₀ Θ = Θ r`, and
  `(e c₀ Θ) k = h (e c₀ Θ)` for every available `k`), then a minimal available `k` with `Θk ≠ 0` has a
  minimal available `e` with `e(Θk) = Θk`: some reading atom `c₀` keeps `(c₀Θ)k ≠ 0`, and the
  transport from one live chart at `c₀` reaches the whole piece (`transport_from_one_live_chart`);
* `BentCellPremises.wholeTransport_right`: the same for a slot piece with the data of the piece at
  the candidates, the chart being `BentCellPremises.slotChart`.

Paper: Lemma 15.17(d); Section 15.12, Step 9, the paragraph on minimal projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open SymPlGH.Evaluation.Odd.Record RecordDatum
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open RNatCell

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders} (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

set_option hygiene false in
local notation "Eb" => E

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (E).srt (E).rs (E).readerL (E).readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWireSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWire_lawsSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "WFPB" => Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

set_option hygiene false in
local notation "SAB" => ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb))

set_option hygiene false in
/-- **The chart of a piece at the candidates** of the paper's Step 9: at every reading atom `c₀`, every
minimal available `e` with `e c₀ Θ ≠ 0` and every available `k`, `e c₀ Θ = Θ r` and
`(e c₀ Θ) k = h (e c₀ Θ)` for central idempotents `r`, `h`. -/
def BentCellPremises.ChartsAt (B : BentCellPremises cell Np R' X E) (p : Fin (Ib).datum.slotMatePieces) : Prop :=
  ∀ c₀, (SAB).IsAtom c₀ → ∀ e, RecordDatum.MinimalAvail (Rb) (AvB) e → ∀ k, AvB k →
    RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p) ≠ 0 →
      (∃ r, (Rb).IsCentral r ∧ (Rb).prod r r = r ∧
        RecordDatum.rcut (lawsb) r (rdW p) = RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p)) ∧
      (∃ h, (Rb).IsCentral h ∧ (Rb).prod h h = h ∧
        RecordDatum.rcut (lawsb) k (RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p)) =
          RecordDatum.ocut (Rb) h (RecordDatum.ocut (Rb) ((Rb).prod e c₀) (rdW p)))

include rd hδ in
/-- **The transport from the right through a whole piece at a cell, from its charts**: for a minimal
available `k` with `Θk ≠ 0` there is a minimal available `e` with `e(Θk) = Θk`. -/
theorem BentCellPremises.wholeTransport_right_of_charts (hsupp : X.SupportRecord pair)
    (B : BentCellPremises cell Np R' X E) (p : Fin (Ib).datum.slotMatePieces) (hch : SymPlGH.Paper.Section15.BentCellPremises.ChartsAt B p)
    {k : (Rb).Reg → (Ib).L.K} (hk : RecordDatum.MinimalAvail (Rb) (AvB) k)
    (hlive' : rcut (lawsb) k (rdW p) ≠ 0) :
    ∃ e, RecordDatum.MinimalAvail (Rb) (AvB) e ∧
      ocut (Rb) e (rcut (lawsb) k (rdW p)) = rcut (lawsb) k (rdW p) := by
  obtain ⟨hkc, hkk⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hk.1
  obtain ⟨c₀, hc, hlive⟩ :=
    SymPlGH.Paper.Section15.BentCellPremises.exists_atom_rcut_ne_zero B hkc p hlive'
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcup_r := Np.bendAdjoin_realized_ocup R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcapR := Np.bendAdjoin_realized_ocap R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hΘR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false
    hwire p
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  have hc₀c : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hpass : ocut (Rb) c₀ (rdW p) = rcut (lawsb) c₀ (rdW p) :=
    ocut_eq_rcut_of_letterCentralOn hc.1.1 (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨_, rfl⟩) (rdW p)
      (hrdb p)
  have hkAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (k a)) := hk.1.2.2.resolve_left fun h =>
    hk.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  obtain ⟨e, heM, hsuppE⟩ := FrobNewCodes.Placement.bendAdjoin_transport_support R' Np cell.xfer cell.roots C cell.conj
    cell.keep X E rd hP hcup_r finite hsnake (hrdb p) hΘR hkc hkAct hlive'
  obtain ⟨⟨β, hg⟩, μ, hg'⟩ := FrobNewCodes.Placement.bendAdjoin_transport_scalars R' Np cell.xfer cell.roots C
    cell.conj cell.keep X E rd hP hcapR finite hsnake hbends (hrdb p) (hri p) (hra p) hΘR hk heM.1
  obtain ⟨hec, hee⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
  obtain ⟨h1, -⟩ := transport_from_one_live_chart hsnake hbends (hrdb p) (hri p) (hra p) hec hee heM.2.1 hkc hkk
    hc₀C hc₀c hpass hlive hsuppE hg hg' (hch c₀ hc e heM k hk.1)
  exact ⟨e, heM, h1⟩

include rd hδ in
/-- **The charts of a slot piece at a cell** from the data of the piece at the candidates
(`BentCellPremises.slotChart`). -/
theorem BentCellPremises.chartsAt_of_slotParts (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces)
    (hS : ∀ c₀ (hc : (SAB).IsAtom c₀) e, RecordDatum.MinimalAvail (Rb) (AvB) e →
      B.SlotPartsAt hc ((Rb).prod e c₀) p) :
    SymPlGH.Paper.Section15.BentCellPremises.ChartsAt B p := fun c₀ hc e he _ hk =>
  B.slotChart rd hδ hav hsupp hc hw p he.1 he.2.1 (hS c₀ hc e he) hk

include rd hδ in
/-- **The transport from the right through a whole slot piece at a cell**: for a minimal available
`k` with `Θk ≠ 0` there is a minimal available `e` with `e(Θk) = Θk`, given the data of the piece at
the candidates `e c₀` of every reading atom `c₀`. -/
theorem BentCellPremises.wholeTransport_right (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces)
    (hS : ∀ c₀ (hc : (SAB).IsAtom c₀) e, RecordDatum.MinimalAvail (Rb) (AvB) e →
      B.SlotPartsAt hc ((Rb).prod e c₀) p)
    {k : (Rb).Reg → (Ib).L.K} (hk : RecordDatum.MinimalAvail (Rb) (AvB) k)
    (hlive : rcut (lawsb) k (rdW p) ≠ 0) :
    ∃ e, RecordDatum.MinimalAvail (Rb) (AvB) e ∧
      ocut (Rb) e (rcut (lawsb) k (rdW p)) = rcut (lawsb) k (rdW p) :=
  SymPlGH.Paper.Section15.BentCellPremises.wholeTransport_right_of_charts rd hδ hsupp B p
    (SymPlGH.Paper.Section15.BentCellPremises.chartsAt_of_slotParts rd hδ hav hsupp B hw p hS) hk hlive

end Bent

end SymPlGH.Paper.Section15
