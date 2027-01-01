module

public import SymPlGH.Evaluation.Odd.Record.EntryBentChartCut
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotTable
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomDensityAssembly
public import SymPlGH.Evaluation.Odd.Record.CarriesActualCut
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestInputsRoute
public import SymPlGH.Evaluation.Odd.Record.Cut.CutReadersLaws
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCapMarginals
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block densities at a corner of the bend datum

Lemmas 15.16, 15.17 and 15.24, Theorem 15.20.

At an atom `c₀` of the scalars passing the embedded letters, with positions and carriers at `c₀`, the charts of the
slot pieces cut by `c₀` are the uncut charts cut by `c₀` (`RNatCell.BentCornerParts.charts_facts`), the uncut charts
being bimodule maps (`RNatCell.BentCellPremises.obimod_slotCharts`). On the images of the shaped inputs with natural
letter caps (`wembLetterDom`), read through the table of the slot pieces at the wire datum (`RecordDatum.wirePieceAt`),
every table of stored blocks over lawful readings at the atoms below `c₀` has the block densities at those atoms
(`RNatCell.BentCornerParts.atomDensityData`).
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


namespace RecordDatum.WholeLifts

variable {L₀ : ExactFieldPresentation} {R₀ : RecordDatum L₀} {laws₀ : R₀.Laws} {W₀ : R₀.WholeLifts laws₀} {p : ℕ}
  {base base₁ : Fin p → Fin R₀.letters} {rd : R₀.PieceReaders base} {rd₁ : R₀.PieceReaders base₁}

/-- **The charts along equal letters of the pieces with equal readers are bimodule maps** when the charts are. -/
theorem LocalCharts.obimod_congrBase (hb : base₁ = base) (hrd : HEq rd₁ rd) {Ch : W₀.LocalCharts rd₁}
    (h : ∀ a, R₀.OBimod laws₀ (Ch.chart a)) : ∀ a, R₀.OBimod laws₀ ((Ch.congrBase hb hrd).chart a) := by
  subst hb
  cases eq_of_heq hrd
  exact h

end RecordDatum.WholeLifts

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
local notation "domW" => wembLetterDom (Wb) (Ib).laws

include Np in
include rd hδ in
/-- **The uncut charts of the slot pieces at a corner are bimodule maps** (Lemma 17.24): the actions of the fused pair
actions realized physically at the bend frame are bimodule maps. -/
theorem BentCellPremises.obimod_slotCharts (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT) :
    ∀ a, (Rb).OBimod (lawsb) ((ChU).chart a) := by
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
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
  exact LocalCharts.obimod_congrBase (hbW) (hιW) fun a =>
    RecordVacua.ExteriorActions.obimod_chart_of_actions (fun b => (hl b).1) (fun b => (hr b).1) _

/-- The bound of the tables at the bend datum: at least two and the arity bound of the coupons. -/
abbrev bentBound {L₀ : ExactFieldPresentation} (Rd : RecordDatum L₀) : ℕ := max 2 (couponArityBound Rd.signature)

set_option maxHeartbeats 12000000

include Np in
/-- **The block densities at a corner of the bend datum** (Theorem 15.20 and Lemma 15.24): with
positions and carriers at an atom `c₀` of the scalars passing the embedded letters, the bent trees and caps of the cut
charts neutral, for every parity, lawful readings at the atoms below `c₀` and table of stored blocks over them with the
bound `bentBound`, the block densities at every atom below `c₀` on the images of the inputs with natural letter caps,
read through the table of the slot pieces. -/
def BentCornerParts.atomDensityData (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerParts B c₀ hc tyN)
    (hneu : ∀ (M : List (Fin (Ib).datum.slotPieces))
      (t' : Expr (Rb).signature [] (M.map (wemb ∘ (Ib).datum.slotPieceBase))), Bend.IsFlatTreeState t' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentTree (SCh) M t' ℓ'))
    (hneuCap : ∀ (M : List (Fin (Ib).datum.slotPieces))
      (cs' : Expr (Rb).signature (M.map (wemb ∘ (Ib).datum.slotPieceBase)) []), IsCapSystem cs' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentCap (SCh) M cs' ℓ'))
    (p₀ : Fin (Ib).datum.slotPieces) (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts B.Cw).Atom, (WireCell.lifts B.Cw).AtomReading (SCh).ty
      ((WireCell.lifts B.Cw).dim ∘ (SCh).ty) par e)
    (hρT : ∀ e : (WireCell.lifts B.Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (WireCell.lifts B.Cw).StoredTable (CLB) (XGK) (SCh) ((WireCell.lifts B.Cw).dim ∘ (SCh).ty) (fun _ => par) ρT
      (bentBound (Rb)) fun e => (Rb).prod e.1 c₀ = e.1)
    (e : (WireCell.lifts B.Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1) :
    AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) (SCh) c₀
      (WireCell.lifts_laws B.hC)
      ((WireCell.lifts B.Cw).split (WireCell.lifts_laws B.hC) fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1)
      e he (ρT e) (hρT e he)
      (T.genDataAt (S := wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) e) (domW)
      (T.AtBlock (S := wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) e) :=
  have hF := Pt.charts_facts rd hδ hav hsupp
  have hch := B.obimod_slotCharts rd hδ hav hsupp hc tyN
  have hW := WireCell.lifts_laws B.hC
  have hcC : (Rb).IsCentral c₀ := hc.1.1.1
  have hcs : (Rb).star c₀ = c₀ := hc.2.1
  have hcc : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hpiv : (Rb).PivotalBends' := adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
      (Eb).readerL)
    (X.fusedBendWire_capsSys (Eb).srt (Eb).rs (Eb).readerL false).1 (X.fusedBendWire_capsSys (Eb).srt (Eb).rs
        (Eb).readerL false).2
  have hbaseS : ∀ a, (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a ∈ Set.range wemb := fun a => ⟨_, rfl⟩
  have hls : ∀ a, (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a ∈ Set.range wemb ∧
      (Rb).dual ((wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a) ∈ Set.range wemb := fun a =>
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hrb : ∀ a, (Rb).OBimod (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c₀ a) :=
    obimod_cutReaders hcC (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader
  have hri : ∀ a, ocomp (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c₀ a) (wireCornerReaders (Ib) (Wb) (hWb) c₀ a) =
      wireCornerReaders (Ib) (Wb) (hWb) c₀ a :=
    cutReaders_idem hcC hcc (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).reader_idem
  have hra : ∀ a, oadj (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c₀ a) = wireCornerReaders (Ib) (Wb) (hWb) c₀ a :=
    cutReaders_adj hcC (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader hcs
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader
  have hsplit := (WireCell.lifts B.Cw).split hW fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1
  have hlsupp := fun a e' hne =>
    prod_leftSupp_of_reach_ne (V := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) hW hF.1 hsnake hF.2.1 hrb a e' hne
  have htrp := transportPath_gap hW hrb hri hF.2.1 hra hsnake hF.1
  have hTS := transportStateLaws_of hF.1 hW hsnake hF.2.1 hrb hri hra
  have hbase : ∀ y, (domW) y →
      ((wireTableShared (Ib) (Wb) (hWb) hW par hρT T).pieceWordAt (wirePieceAt (Wb) p₀) y).map
        (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base = y.word := fun y hy => by
    refine treeSel_map_of_mem _ _ (fun a ha rs => ?_) _ _
    obtain ⟨b, rfl⟩ := mem_range_wemb_of_wembLetterDom hy a ha
    exact base_wirePieceAt_wemb (Wb) (lawsb) _ _ par _ _ _ p₀ b _
  have hslot := slotOf_wirePieceAt (Wb) (lawsb) ((WireCell.lifts B.Cw).dim ∘ (SCh).ty)
    (fun a => hW.dim_pos ((SCh).ty a)) par T.fitCount T.fitSites T.fitCoeff p₀
  have b₀ : Fin T.fitCount := Fin.natAdd T.count ⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩⟩
  have D := StoredTable.atomDensityDataOf (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (c₀ := c₀) (Ch := SCh)
    (proj := fun _ => 0) (pass := fun _ _ => 0) (T := T) (ι := Equiv.refl _)
    (hsites := fun _ => rfl) (hcoeff := fun _ => rfl) (hr := (Rb).rdim_pos (lawsb)) (ls := Set.range wemb)
    (hA := hF.2.2.2.1) (hcut := hF.2.2.2.2) (hc_l := hc.1.1) (hls := hls) (hcS := hc.1.2) (hch := hch) (hW := hW)
    (hC := hF.1) (hRd := hF.2.1) (hc₀i := hcc) (hc₀s := hcs) (snake := hsnake) (hb := hbends) (hlsupp := hlsupp)
    (hmul := fun U _ _ hx hy => act_stateMul hW hF.1 U hx hy) (htrp := htrp) (hTS := hTS) (hρ := hρT)
    (hFa := fun _ _ _ hk h => closedBelow_of_letterCentralOn (obimod_cutReaders hcC
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader) hbaseS hc.1.1 hc.1.2 hcs hcc h hk)
    (hneu := hneu) (hreach := hF.2.2.1)
    (hgrp := fun t ht ℓ v hv => (positions_length_le_couponArityBound _ ht ℓ v hv).trans (le_max_right _ _))
    (hsplit := hsplit) (e := e) (he := he) (hFe := he) (b₀ := b₀) (pa := wirePieceAt (Wb) p₀) (pa_slot := hslot)
    (dom := domW) (hbase := hbase)
    (Jc := T.capStoredIdx (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (Equiv.refl _) b₀ e)
    (hcfit := fun y => T.capStoredIdx_fit (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (Equiv.refl _)
      (fun _ => rfl)
      (le_max_right _ _) b₀ e _ y)
    (hcp := T.capIdxPrintedOn (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (Equiv.refl _) b₀ e _ _)
    (hneuCap := hneuCap)
    (hJc := fun y hy _ _ hD n hn =>
      T.capStoredIdx_isMarginal (V := wireTableShared (Ib) (Wb) (hWb) hW par hρT T)
        (proj := fun _ => 0) (pass := fun _ _ => 0)
        (hA := WholeLifts.carriesActual_of_cut (hc := hc.1.1) (hcc := hcc) (hcs := hcs) (hls := hls)
          (hrdb := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader)
          (hrdadj := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader) hc.1.2 hF.2.2.2.1 hch hF.2.2.2.2)
        (hW := hW) (hC := hF.1) (hRd := hF.2.1) (hrb := hrb) (hri := hri) (hra := hra)
        (snake := hsnake) (hb := hbends) (hlsupp := hlsupp)
        (hmul := fun U _ _ hx hy => act_stateMul hW hF.1 U hx hy) (htrp := htrp) (hT := hTS) (hρ := hρT)
        (hFa := fun _ _ _ hk h => closedBelow_of_letterCentralOn (obimod_cutReaders hcC
          (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader) hbaseS hc.1.1 hc.1.2 hcs hcc h hk)
        (hneuCap := hneuCap) (hreach := hF.2.2.1) (hsplit := hsplit) (hp := hpiv) (ι := Equiv.refl _)
        (hsites := fun _ => rfl) (hcoeff := fun _ => rfl) (h2 := le_max_left _ _) (b₀ := b₀) (hFe := he)
        (hpar := rfl) (hw := hbase y hy) (hcap := capsUse_wembLetterDom hy)
        (hnat := capsNatural_wembLetterDom (hWb) hy) (ℓ := y.capLabels) (hD := hD) (n := n) (hn := hn))
  D

set_option maxHeartbeats 200000

include Np in
/-- **The bent trees and caps of the cut charts of a corner are neutral** (Section 15). -/
def BentCornerParts.Neutral {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (_ : BentCornerParts B c₀ hc tyN) : Prop :=
  (∀ (M : List (Fin (Ib).datum.slotPieces))
      (t' : Expr (Rb).signature [] (M.map (wemb ∘ (Ib).datum.slotPieceBase))), Bend.IsFlatTreeState t' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentTree (SCh) M t' ℓ')) ∧
    ∀ (M : List (Fin (Ib).datum.slotPieces))
      (cs' : Expr (Rb).signature (M.map (wemb ∘ (Ib).datum.slotPieceBase)) []), IsCapSystem cs' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentCap (SCh) M cs' ℓ')

include Np in
/-- **The block densities at a corner of the bend datum** (Theorem 15.20 and Lemma 15.24): with positions and carriers
at the corner and the bent trees and caps of its cut charts neutral, the bound `bentBound` and the block densities
of `BentCornerParts.atomDensityData`, the wire letters read through the slot piece of the first fused letter. -/
def BentCornerParts.densities (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerParts B c₀ hc tyN) (hN : Pt.Neutral) :
    BentCornerDensities hatoms B c₀ hc tyN where
  bound := bentBound (Rb)
  hden par ρT hρT T e he := Pt.atomDensityData rd hδ hav hsupp (hatoms := hatoms) hN.1 hN.2
    ((Ib).datum.slotPieceAt (show Fin (Ib).datum.letters from (0 : Fin 2)) none) par ρT hρT T e he

set_option hygiene false in
local notation "EXE" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl e tyE
  (B.cornerType hc)

set_option hygiene false in
local notation "SCE" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXE).cut e).charts

set_option hygiene false in
local notation "ChUE" => (((EXE).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

set_option hygiene false in
local notation "XGE" => LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXE).toLocalActions.charts (qB))
  (B.Cw.vacua.VacGen (qB))

include Np in
include rd hδ in
/-- **The uncut charts of the slot pieces at the types of a class corner are bimodule maps** (Lemma 17.24). -/
theorem BentCellPremises.obimod_slotChartsAt (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (e : (Rb).Reg → (Ib).L.K) (tyE : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT) :
    ∀ a, (Rb).OBimod (lawsb) ((ChUE).chart a) := by
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hFφ : ∀ c, OPhys (lawsb) (PFB) (B.Fl.φ c) := fun c =>
    Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire (B.Fl.obimod_φ c) (B.hreal c)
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
  exact LocalCharts.obimod_congrBase (hbW) (hιW) fun a =>
    RecordVacua.ExteriorActions.obimod_chart_of_actions (fun b => (hl b).1) (fun b => (hr b).1) _

open scoped Notation.EXT

set_option hygiene false in
local notation "SCT" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXT).cut e).charts

set_option hygiene false in
local notation "ChUT" => (((EXT).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

open scoped Notation.XGT

set_option maxHeartbeats 12000000 in
include Np in
/-- **The block densities at a class corner of the bend datum** (Theorem 15.20 and Lemma 15.24): as
`BentCornerParts.atomDensityData`, at a class corner `e` below the corner `c₀` (a whole-lift scalar passing the
vacua and the readers, the atoms below it closed under the paths of its cut readers), with the types of the pieces at
it: the block densities at every atom below `e` on the images of the inputs with natural letter caps, read through
the table of the slot pieces (`StoredTable.atomDensityDataOfPass`: reader passage in place of letter passage). -/
def BentCornerPartsMem.atomDensityData (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mb tyM)
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e)
    (hT : ∀ a, ocut (Rb) e (rdW a) = rcut (lawsb) e (rdW a))
    (hR : ∀ a, ocut (Rb) e (wireSlotReader (Wb) (lawsb) a) = rcut (lawsb) e (wireSlotReader (Wb) (lawsb) a))
    (hcl : ClosedBelow (WireCell.lifts B.Cw) (wireCornerReaders (Ib) (Wb) (hWb) e) e)
    (hS : (WireCell.lifts B.Cw).Scalar e)
    (hneu : ∀ (M : List (Fin (Ib).datum.slotPieces))
      (t' : Expr (Rb).signature [] (M.map (wemb ∘ (Ib).datum.slotPieceBase))), Bend.IsFlatTreeState t' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentTree (SCT) M t' ℓ'))
    (hneuCap : ∀ (M : List (Fin (Ib).datum.slotPieces))
      (cs' : Expr (Rb).signature (M.map (wemb ∘ (Ib).datum.slotPieceBase)) []), IsCapSystem cs' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentCap (SCT) M cs' ℓ'))
    (p₀ : Fin (Ib).datum.slotPieces) (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ k : (WireCell.lifts B.Cw).Atom, (WireCell.lifts B.Cw).AtomReading (SCT).ty
      ((WireCell.lifts B.Cw).dim ∘ (SCT).ty) par k)
    (hρT : ∀ k : (WireCell.lifts B.Cw).Atom, (Rb).prod k.1 e = k.1 → (ρT k).Laws)
    (T : (WireCell.lifts B.Cw).StoredTable (CLB) (XGT) (SCT) ((WireCell.lifts B.Cw).dim ∘ (SCT).ty) (fun _ => par) ρT
      (bentBound (Rb)) fun k => (Rb).prod k.1 e = k.1)
    (k : (WireCell.lifts B.Cw).Atom) (hk : (Rb).prod k.1 e = k.1) :
    AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) (SCT) e
      (WireCell.lifts_laws B.hC)
      ((WireCell.lifts B.Cw).split (WireCell.lifts_laws B.hC) fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1)
      k hk (ρT k) (hρT k hk)
      (T.genDataAt (S := wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) k) (domW)
      (T.AtBlock (S := wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) k) :=
  have hF := Pt.charts_facts rd hδ hav hsupp hMb hV he hT
  have hch := B.obimod_slotChartsAt rd hδ hav hsupp hc e (tyM e he)
  have hW := WireCell.lifts_laws B.hC
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hpiv : (Rb).PivotalBends' := adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
      (Eb).readerL)
    (X.fusedBendWire_capsSys (Eb).srt (Eb).rs (Eb).readerL false).1 (X.fusedBendWire_capsSys (Eb).srt (Eb).rs
        (Eb).readerL false).2
  have hls : ∀ a, (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a ∈ Set.range wemb ∧
      (Rb).dual ((wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a) ∈ Set.range wemb := fun a =>
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hrb : ∀ a, (Rb).OBimod (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) e a) :=
    obimod_cutReaders hcC (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader
  have hri : ∀ a, ocomp (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) e a) (wireCornerReaders (Ib) (Wb) (hWb) e a) =
      wireCornerReaders (Ib) (Wb) (hWb) e a :=
    cutReaders_idem hcC hcc (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).reader_idem
  have hra : ∀ a, oadj (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) e a) = wireCornerReaders (Ib) (Wb) (hWb) e a :=
    cutReaders_adj hcC (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader hcs
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader
  have hsplit := (WireCell.lifts B.Cw).split hW fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1
  have hlsupp := fun a e' hne =>
    prod_leftSupp_of_reach_ne (V := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) hW hF.1 hsnake hF.2.1 hrb a e' hne
  have htrp := transportPath_gap hW hrb hri hF.2.1 hra hsnake hF.1
  have hTS := transportStateLaws_of hF.1 hW hsnake hF.2.1 hrb hri hra
  have hbase : ∀ y, (domW) y →
      ((wireTableShared (Ib) (Wb) (hWb) hW par hρT T).pieceWordAt (wirePieceAt (Wb) p₀) y).map
        (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base = y.word := fun y hy => by
    refine treeSel_map_of_mem _ _ (fun a ha rs => ?_) _ _
    obtain ⟨b, rfl⟩ := mem_range_wemb_of_wembLetterDom hy a ha
    exact base_wirePieceAt_wemb (Wb) (lawsb) _ _ par _ _ _ p₀ b _
  have hslot := slotOf_wirePieceAt (Wb) (lawsb) ((WireCell.lifts B.Cw).dim ∘ (SCT).ty)
    (fun a => hW.dim_pos ((SCT).ty a)) par T.fitCount T.fitSites T.fitCoeff p₀
  have b₀ : Fin T.fitCount := Fin.natAdd T.count ⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩⟩
  have hM : ∀ a, ocomp (lawsb) (middleCut (lawsb) (wemb ((Ib).datum.slotPieceBase a)) e)
      (ocut (Rb) e ((ChUT).chart a)) = ocut (Rb) e ((ChUT).chart a) := fun a =>
    middleCut_chart_of_reader hcC hR hcc (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader a
      (by have h := reader_chart hF.1 hrb hsnake hri a; rw [hF.2.2.2.2] at h; exact h)
  have D := StoredTable.atomDensityDataOfPass (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (c₀ := e)
    (Ch := SCT) (proj := fun _ => 0) (pass := fun _ _ => 0) (T := T) (ι := Equiv.refl _)
    (hsites := fun _ => rfl) (hcoeff := fun _ => rfl) (hr := (Rb).rdim_pos (lawsb))
    (hA := hF.2.2.2.1) (hcut := hF.2.2.2.2) (hc₀ := hcC) (hcR := hR) (hcS := hS) (hch := hch) (hW := hW)
    (hC := hF.1) (hRd := hF.2.1) (hc₀i := hcc) (hc₀s := hcs) (snake := hsnake) (hb := hbends) (hlsupp := hlsupp)
    (hmul := fun U _ _ hx hy => act_stateMul hW hF.1 U hx hy) (htrp := htrp) (hTS := hTS) (hρ := hρT)
    (hFa := fun _ _ _ hk' h => hcl h hk')
    (hneu := hneu) (hreach := hF.2.2.1)
    (hgrp := fun t ht ℓ v hv => (positions_length_le_couponArityBound _ ht ℓ v hv).trans (le_max_right _ _))
    (hsplit := hsplit) (e := k) (he := hk) (hFe := hk) (b₀ := b₀) (pa := wirePieceAt (Wb) p₀) (pa_slot := hslot)
    (dom := domW) (hbase := hbase)
    (Jc := T.capStoredIdx (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (Equiv.refl _) b₀ k)
    (hcfit := fun y => T.capStoredIdx_fit (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (Equiv.refl _)
      (fun _ => rfl)
      (le_max_right _ _) b₀ k _ y)
    (hcp := T.capIdxPrintedOn (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) (Equiv.refl _) b₀ k _ _)
    (hneuCap := hneuCap)
    (hJc := fun y hy _ _ hD n hn =>
      T.capStoredIdx_isMarginal (V := wireTableShared (Ib) (Wb) (hWb) hW par hρT T)
        (proj := fun _ => 0) (pass := fun _ _ => 0)
        (hA := carriesActual_of_cutPass (hc := hcC) (hcR := hR) (hcc := hcc) (hcs := hcs)
          (hrdb := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader)
          (hrdadj := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader) hS hF.2.2.2.1 hch hM hF.2.2.2.2)
        (hW := hW) (hC := hF.1) (hRd := hF.2.1) (hrb := hrb) (hri := hri) (hra := hra)
        (snake := hsnake) (hb := hbends) (hlsupp := hlsupp)
        (hmul := fun U _ _ hx hy => act_stateMul hW hF.1 U hx hy) (htrp := htrp) (hT := hTS) (hρ := hρT)
        (hFa := fun _ _ _ hk' h => hcl h hk')
        (hneuCap := hneuCap) (hreach := hF.2.2.1) (hsplit := hsplit) (hp := hpiv) (ι := Equiv.refl _)
        (hsites := fun _ => rfl) (hcoeff := fun _ => rfl) (h2 := le_max_left _ _) (b₀ := b₀) (hFe := hk)
        (hpar := rfl) (hw := hbase y hy) (hcap := capsUse_wembLetterDom hy)
        (hnat := capsNatural_wembLetterDom (hWb) hy) (ℓ := y.capLabels) (hD := hD) (n := n) (hn := hn))
  D

include Np in
/-- **The bent trees and caps of the cut charts at a class corner are neutral** (Section 15). -/
def BentCornerPartsMem.NeutralAt {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (_ : BentCornerPartsMem B c₀ hc Mb tyM)
    {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) : Prop :=
  (∀ (M : List (Fin (Ib).datum.slotPieces))
      (t' : Expr (Rb).signature [] (M.map (wemb ∘ (Ib).datum.slotPieceBase))), Bend.IsFlatTreeState t' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentTree (SCT) M t' ℓ')) ∧
    ∀ (M : List (Fin (Ib).datum.slotPieces))
      (cs' : Expr (Rb).signature (M.map (wemb ∘ (Ib).datum.slotPieceBase)) []), IsCapSystem cs' →
        ∀ ℓ', (WireCell.lifts B.Cw).NeutralMap (U := []) ((WireCell.lifts B.Cw).bentCap (SCT) M cs' ℓ')

include Np in
/-- **The block densities at a class corner** (Theorem 15.20 and Lemma 15.24): with the bent trees and caps of its
cut charts neutral, the bound `bentBound` and the block densities of `BentCornerPartsMem.atomDensityData`. -/
def BentCornerPartsMem.densitiesAt (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mb tyM)
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e)
    (hT : ∀ a, ocut (Rb) e (rdW a) = rcut (lawsb) e (rdW a))
    (hR : ∀ a, ocut (Rb) e (wireSlotReader (Wb) (lawsb) a) = rcut (lawsb) e (wireSlotReader (Wb) (lawsb) a))
    (hcl : ClosedBelow (WireCell.lifts B.Cw) (wireCornerReaders (Ib) (Wb) (hWb) e) e)
    (hS : (WireCell.lifts B.Cw).Scalar e) (hN : Pt.NeutralAt he) :
    BentCornerDensitiesAt hatoms B c₀ hc e (tyM e he) where
  bound := bentBound (Rb)
  hden par ρT hρT T k hk := Pt.atomDensityData rd hδ hav hsupp (hatoms := hatoms) hMb hV he hT hR hcl hS hN.1 hN.2
    ((Ib).datum.slotPieceAt (show Fin (Ib).datum.letters from (0 : Fin 2)) none) par ρT hρT T k hk

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
