module

public import SymPlGH.Evaluation.Odd.Record.EntryBentMember
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartsActual
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The charts of a corner at the bend datum as the cut of actual charts

Lemmas 13.28, 15.16 and 15.17, Section 15.

At an atom `c₀` of the scalars passing the embedded letters, with positions and carriers at `c₀`, the fused pair
actions of the hosts at the types of the pieces cut by `c₀` are lawful (`bentExterior_cut_laws`), realized physically
with the cups, caps and readers. So the charts of the slot pieces at `c₀` are lawful, with the laws of their readers and
the reach (`RNatCell.BentCornerParts.charts_facts`), and they are the cut by `c₀` of the uncut charts of the slot
pieces, over which the whole lifts are actual with the generators of the uncut charts and the vacua: an actual map at
an atom below `c₀` is the cut by that atom of a physical map (Section 15). The readers of all slot mate pieces cut by
`c₀` reach a member from every member at which they are live (`RNatCell.BentCornerParts.reach_cutWireSmReaders`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts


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
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.HW
  Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}

open scoped Notation.tyK_2 Notation.EXK_SCh_etc Notation.Pf Notation.κf


set_option hygiene false in
local notation "EXE" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl e
  (tyM e he) (B.cornerType hc)

set_option hygiene false in
local notation "tyE" => tyM e he

set_option hygiene false in
local notation "SCE" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXE).cut e).charts

set_option hygiene false in
local notation "ChUE" => (((EXE).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

set_option hygiene false in
local notation "XGE" => LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXE).toLocalActions.charts (qB))
  (B.Cw.vacua.VacGen (qB))

set_option maxHeartbeats 1600000

include Np in
include rd hδ in
/-- **The charts of a corner at the bend datum** (Lemmas 13.28, 15.16 and 15.17, Section 15): with positions
and carriers at an atom `c₀` of the scalars passing the embedded letters, the charts of the slot pieces cut by `c₀`
are lawful with the laws of their readers and the reach, the whole lifts are actual over the uncut charts of the slot
pieces with the generators of the uncut charts and the vacua, and the cut charts are the uncut charts cut by `c₀`. -/
theorem BentCornerParts.charts_facts (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerParts B c₀ hc tyN) :
    (SCh).Laws ∧ (WireCell.lifts B.Cw).ReaderLaws (wireCornerReaders (Ib) (Wb) (hWb) c₀) ∧
      (∀ (a : Fin (Ib).datum.slotPieces) (e : (WireCell.lifts B.Cw).Atom),
        ocut (Rb) e.1 (wireCornerReaders (Ib) (Wb) (hWb) c₀ a) ≠ 0 →
          (WireCell.lifts B.Cw).reach (wireCornerReaders (Ib) (Wb) (hWb) c₀) a e ≠ none) ∧
      (WireCell.lifts B.Cw).Actual (CLB) (XGK) (ChU) ∧ SCh = (ChU).cutBy c₀ := by
  have hk : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hmate := fun (k : (WireCell.lifts B.Cw).Atom) (_ : (Rb).prod k.1 c₀ = k.1) (a : Fin (Ib).datum.slotMatePieces) =>
    exists_mate_cutWireSmReaders (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
          (Eb).readerL)
      ((Eb).readerCount_pos hk) hc.1.1 k.1 a
  have hG := wireCutGrams_of_grams (Wb) (hWb) (fun a => (Ib).datum.obimod_smReader (Ib).laws a) hc.1.1.1 hc.2.1
    hc.2.2.1 (fun a => hc.1.1.2 _ ⟨_, rfl⟩) (fun _ => (B.Cw.dB : X.L.K)) (fun a => (B.gram_spec hk a).1)
    (fun a => (B.gram_spec hk a).2.1) (fun a => (B.gram_spec hk a).2.2.1) (fun a => (B.gram_spec hk a).2.2.2)
  have hlive : ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc (tyN a)) = c₀ :=
    Pt.hlive
  have hE : ((EXK).cut c₀).Laws :=
    FrobNewCodes.Placement.bentExterior_cut_laws B.hC B.hbp B.hbpw hc.1.1.1 (B.hcV c₀ hc) hc.2.2.1 hrdb hri B.hrdV
      (RecordDatum.RecordVacua.prod_inc_cornerTy hlive (B.prod_inc_cornerType hc)) Pt.hzl Pt.hzz
      (B.cornerInc_letterCentral hc) (B.cornerInc_idem hc) Pt.hsum Pt.hzw (B.cornerInc_prod hc) Pt.K
      Pt.ρL Pt.ρR Pt.hcar
  have hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hFφ : ∀ c, OPhys (lawsb) (PFB) (B.Fl.φ c) := fun c =>
    Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire (B.Fl.obimod_φ c) (B.hreal c)
  have hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseW a)) := fun a =>
    Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hrd : ∀ a, OPhys (lawsb) (PFB) (rdW a) := fun a =>
    Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire a
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false hwire
  have hl : ∀ a, OPhys (lawsb) (PFB) ((EXK).lact a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hr : ∀ a, OPhys (lawsb) (PFB) ((EXK).ract a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hrr : ∀ a, ocomp (lawsb) (rdW a) ((EXK).ract a) = (EXK).ract a :=
    FrobNewCodes.Placement.bentExterior_ract_reader hri
  have hinc : ∀ a, (Rb).prod c₀ ((WireCell.lifts B.Cw).inc ((EXK).ty a)) = c₀ :=
    FrobNewCodes.Placement.prod_inc_bentExterior hlive (B.prod_inc_cornerType hc)
  have hX := WireCell.record_laws B.hC
  have hcC : (Rb).IsCentral c₀ := hc.1.1.1
  have hcs : (Rb).star c₀ = c₀ := hc.2.1
  have hcc : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hb : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
  have hrdc : B.Cw.vacua.Readers (fun a => ocut (Rb) c₀ (rdW a)) :=
    RecordVacua.readers_cutReaders hX hcC (B.hcV c₀ hc) B.hrdV hrdb
  have hRM : (WireCell.lifts B.Cw).ReaderLaws (cutReaders (Rb) c₀ (rdW)) :=
    RecordVacua.wholeLifts_readerLaws B.hY _ (fun a => obimod_ocut hcC (hrdb a)) hrdc
  have hl' : ∀ a, (Rb).OBimod (lawsb) ((EXK).lact a) := fun a => (hl a).1
  have hr' : ∀ a, (Rb).OBimod (lawsb) ((EXK).ract a) := fun a => (hr a).1
  have hXg : PhysicalGens (PFB) (XGK) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb hl hr hcup (fun a => (hrd a).2.1)
  have hAg := actual_gens_sup B.Cw.vacua.wholeLifts (EXK).toLocalActions.charts (CLB) (B.Cw.vacua.VacGen (qB))
  have hpow := fun a => hpow_ocut (lawsb) hcC hcs hcc (RecordVacua.ExteriorActions.obimod_chart_of_actions hl' hr' a)
    (B.Cw.vacua.wholeLifts.hpow_of_chart (EXK).toLocalActions.charts (fun a => hAg.chart a) (fun a => hAg.chart_adj a)
      hparts.1 hparts.2.1 hparts.2.2 hXg a)
  have hCh : ((EXK).cut c₀).charts.Laws :=
    RecordVacua.ExteriorActions.cut_charts_laws hX B.hC.cupCap hcC hcs hcc hinc hrdb hri hra hl' hr' hrr hrdc hE
      hsnake hbends (fun v i => B.hC.trD v i) hpow hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2
  have hreachM := reach_cutReaders_of_mates (WireCell.lifts_laws B.hC) hsnake hc (fun a => ⟨_, rfl⟩) hRM
    (fun a => obimod_ocut hcC (hrdb a)) hCh hmate
  have hcut := heq_cutReaders (hbW) (hιW) c₀
  have hty : ((EXK).cut c₀).charts.ty = (EXK).toLocalActions.charts.ty :=
    ((RecordVacua.ExteriorActions.charts_ty (E := (EXK).cut c₀)).trans
      (RecordVacua.ExteriorActions.cut_ty (E := EXK))).trans (RecordVacua.ExteriorActions.charts_ty (E := EXK)).symm
  have hEq : ((EXK).cut c₀).charts = (EXK).toLocalActions.charts.cutBy c₀ :=
    LocalCharts.eq_cutBy (Ch := ((EXK).cut c₀).charts) (Ch' := (EXK).toLocalActions.charts) hty fun a =>
      heq_of_eq (RecordVacua.ExteriorActions.cut_chart hcC hcc hrdb hri hl' hr' hrr hE a)
  refine ⟨LocalCharts.congrBase_laws (hbW) hcut (LocalCharts.restrict_laws hCh _),
    ReaderLaws.congrBase (hbW) hcut (ReaderLaws.restrict hRM _), reach_congrBase (hbW) hcut (reach_restrict hreachM _),
    (hAg.restrict _).congrBase (hbW) (hιW), ?_⟩
  show (((EXK).cut c₀).charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) hcut = _
  rw [hEq]
  exact LocalCharts.cutBy_congrBase (hbW) (hιW) ((EXK).toLocalActions.charts.restrict (Ib).datum.smSlotPiece) c₀

include Np in
include rd hδ in
/-- **The charts at a member below a corner of the bend datum** (Section 15, Theorem 15.1,
Lemmas 15.16, 15.17 and 17.24): as `BentCornerParts.charts_facts`, with positions and carriers at
the corner and types at the members, at a
member `e` passing the vacua, which passes the readers: the
charts of the slot pieces cut by `e` are lawful with the laws of their readers and the reach, the whole lifts are
actual over the uncut charts at the types of the member, and the cut charts are the uncut charts cut by `e`. -/
theorem BentCornerPartsMem.charts_facts (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mb tyM)
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e)
    (hT : ∀ a, ocut (Rb) e (rdW a) = rcut (lawsb) e (rdW a)) :
    (SCE).Laws ∧ (WireCell.lifts B.Cw).ReaderLaws (wireCornerReaders (Ib) (Wb) (hWb) e) ∧
      (∀ (a : Fin (Ib).datum.slotPieces) (k : (WireCell.lifts B.Cw).Atom),
        ocut (Rb) k.1 (wireCornerReaders (Ib) (Wb) (hWb) e a) ≠ 0 →
          (WireCell.lifts B.Cw).reach (wireCornerReaders (Ib) (Wb) (hWb) e) a k ≠ none) ∧
      (WireCell.lifts B.Cw).Actual (CLB) (XGE) (ChUE) ∧ SCE = (ChUE).cutBy e := by
  have hk : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hec : (Rb).prod e c₀ = e := hMb.below c₀ e he
  have hG := wireMemberGrams_of_grams (Wb) (hWb) (fun a => (Ib).datum.obimod_smReader (Ib).laws a) hcC hcs hcc
    (fun _ => hcC) (fun _ => hcs) (fun _ => hcc) hT (fun _ => (B.Cw.dB : X.L.K))
    (fun a => (B.gram_spec hk a).1) (fun a => (B.gram_spec hk a).2.1) (fun a => (B.gram_spec hk a).2.2.1)
    (fun a => (B.gram_spec hk a).2.2.2)
  have hlive : ∀ a, ocut (Rb) e (rdW a) ≠ 0 →
      (Rb).prod e (B.Cw.vacua.wholeLifts.inc (tyE a)) = e :=
    Pt.hlive e he
  have hE : ((EXE).cut e).Laws :=
    FrobNewCodes.Placement.bentExterior_cut_laws_member B.hC B.hbp B.hbpw hcC (hV c₀ e he) hcc hec hrdb hri
      B.hrdV hlive (B.prod_inc_cornerType hc) Pt.hzl Pt.hzz (B.cornerInc_letterCentral hc)
      (B.cornerInc_idem hc) Pt.hsum Pt.hzw (B.cornerInc_prod hc) (Pt.K e he) (Pt.ρL e he) (Pt.ρR e he)
      (Pt.hcar e he)
  have hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hFφ : ∀ c, OPhys (lawsb) (PFB) (B.Fl.φ c) := fun c =>
    Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire (B.Fl.obimod_φ c) (B.hreal c)
  have hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseW a)) := fun a =>
    Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hrd : ∀ a, OPhys (lawsb) (PFB) (rdW a) := fun a =>
    Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire a
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false hwire
  have hl : ∀ a, OPhys (lawsb) (PFB) ((EXE).lact a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hr : ∀ a, OPhys (lawsb) (PFB) ((EXE).ract a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hrr : ∀ a, ocomp (lawsb) (rdW a) ((EXE).ract a) = (EXE).ract a :=
    FrobNewCodes.Placement.bentExterior_ract_reader hri
  have hinc : ∀ a, (Rb).prod e ((WireCell.lifts B.Cw).inc ((EXE).ty a)) = e :=
    FrobNewCodes.Placement.prod_inc_bentExterior hlive
      (FrobNewCodes.Placement.prod_inc_of_below (B.prod_inc_cornerType hc) hec)
  have hX := WireCell.record_laws B.hC
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hb : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
  have hrdc : B.Cw.vacua.Readers (fun a => ocut (Rb) e (rdW a)) :=
    RecordVacua.readers_cutReaders hX hcC (hV c₀ e he) B.hrdV hrdb
  have hRM : (WireCell.lifts B.Cw).ReaderLaws (cutReaders (Rb) e (rdW)) :=
    RecordVacua.wholeLifts_readerLaws B.hY _ (fun a => obimod_ocut hcC (hrdb a)) hrdc
  have hl' : ∀ a, (Rb).OBimod (lawsb) ((EXE).lact a) := fun a => (hl a).1
  have hr' : ∀ a, (Rb).OBimod (lawsb) ((EXE).ract a) := fun a => (hr a).1
  have hXg : PhysicalGens (PFB) (XGE) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb hl hr hcup (fun a => (hrd a).2.1)
  have hAg := actual_gens_sup B.Cw.vacua.wholeLifts (EXE).toLocalActions.charts (CLB) (B.Cw.vacua.VacGen (qB))
  have hpow := fun a => hpow_ocut (lawsb) hcC hcs hcc (RecordVacua.ExteriorActions.obimod_chart_of_actions hl' hr' a)
    (B.Cw.vacua.wholeLifts.hpow_of_chart (EXE).toLocalActions.charts (fun a => hAg.chart a) (fun a => hAg.chart_adj a)
      hparts.1 hparts.2.1 hparts.2.2 hXg a)
  have hCh : ((EXE).cut e).charts.Laws :=
    RecordVacua.ExteriorActions.cut_charts_laws hX B.hC.cupCap hcC hcs hcc hinc hrdb hri hra hl' hr' hrr hrdc hE
      hsnake hbends (fun v i => B.hC.trD v i) hpow hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2
  have hreachM := RecordDatum.WholeLifts.LocalCharts.reach_live_cut_of_chart hcC hcc (WireCell.lifts_laws B.hC)
    hsnake hbends hrdb hri hra hCh hRM
  have hcut := heq_cutReaders (hbW) (hιW) e
  have hty : ((EXE).cut e).charts.ty = (EXE).toLocalActions.charts.ty :=
    ((RecordVacua.ExteriorActions.charts_ty (E := (EXE).cut e)).trans
      (RecordVacua.ExteriorActions.cut_ty (E := EXE))).trans (RecordVacua.ExteriorActions.charts_ty (E := EXE)).symm
  have hEq : ((EXE).cut e).charts = (EXE).toLocalActions.charts.cutBy e :=
    LocalCharts.eq_cutBy (Ch := ((EXE).cut e).charts) (Ch' := (EXE).toLocalActions.charts) hty fun a =>
      heq_of_eq (RecordVacua.ExteriorActions.cut_chart hcC hcc hrdb hri hl' hr' hrr hE a)
  refine ⟨LocalCharts.congrBase_laws (hbW) hcut (LocalCharts.restrict_laws hCh _),
    ReaderLaws.congrBase (hbW) hcut (ReaderLaws.restrict hRM _), reach_congrBase (hbW) hcut (reach_restrict hreachM _),
    (hAg.restrict _).congrBase (hbW) (hιW), ?_⟩
  show (((EXE).cut e).charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) hcut = _
  rw [hEq]
  exact LocalCharts.cutBy_congrBase (hbW) (hιW) ((EXE).toLocalActions.charts.restrict (Ib).datum.smSlotPiece) e

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
