module

public import SymPlGH.Paper.Section15CutsPrintedFrames
public import SymPlGH.Evaluation.Odd.Record.EntryBentNeutral

/-!
# The laws of a tree state at a class corner of a record frame (Theorem 15.20, Steps 3–6)

At a class corner `c` below an atom `c₀` of the inputs of the route at a record frame (`frameClassInputs`), the
charts of the readers cut by `c` carry the actual whole lifts, are lawful with the laws of their readers, transport
neutral maps along the paths of the cut readers, and the bent tree of every state, of any shape, is neutral at them;
the atoms below `c` are closed under the paths. These are the laws of the block form of a state of any shape at the
members below `c` (`exists_blockForm_bentHulls`, `clusterBlock_stored`), for the shared data of the slot pieces with
the fitted blocks of any table of stored blocks over lawful readings at the atoms below `c`, at any bound.

* `CornerTreeLaws`: the laws at a corner, its charts and its generators;
* `RNatCell.BentCornerPartsMem.cornerTreeLaws`: the laws at a class corner with positions and carriers;
* `frameClassInputs_cornerTreeLaws`: the laws at the charts of every class corner of the inputs at a record frame;
* `EntryCornerInputs.exists_storedTable_at`: a table of stored blocks at every bound;
* `EntryCornerInputs.passingCornerAt`: the class corner as a corner passing the readers of the shared data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The laws of a tree state at a corner** (Theorem 15.20, Steps 3–6): at a corner `c` passing the readers of the
shared data `S`, with charts `Ch` of the cut readers and leg generators `X`: the whole lifts actual over the charts,
the laws of the charts and of the cut readers, the snake and the standard bends, the support of the cut readers, the
action of products of states, the transport of neutral maps along the paths of the cut readers, the transport laws of
states, the bent tree of every state neutral, the reach of the live cut readers, and the atoms below `c` closed under
the paths. -/
structure CornerTreeLaws {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws)
    (S : VerShared R laws) (c : R.Reg → L.K) (Ch : W.LocalCharts (cutReaders R c S.reader)) {q : ℕ}
    (CL : RecordCodeLegs R laws q) (X : LegGens R q) : Prop where
  hA : W.CarriesActual CL X Ch
  hW : W.Laws
  hC : Ch.Laws
  hRd : W.ReaderLaws (cutReaders R c S.reader)
  hc : R.IsCentral c
  hci : R.prod c c = c
  hcs : R.star c = c
  hpass : ∀ a, ocut R c (S.reader a) = rcut laws c (S.reader a)
  hrb : ∀ a, R.OBimod laws (cutReaders R c S.reader a)
  hri : ∀ a, ocomp laws (cutReaders R c S.reader a) (cutReaders R c S.reader a) = cutReaders R c S.reader a
  hra : ∀ a, oadj laws (cutReaders R c S.reader a) = cutReaders R c S.reader a
  snake : R.Snake
  hb : R.StandardBends
  hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach (cutReaders R c S.reader) a e ≠ none →
    R.prod e.1 (Ch.leftSupp a) = e.1
  hmul : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
    R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y)
  htrp : ∀ (L' : List (Fin S.pieces)) {e k : W.Atom}, W.trm (cutReaders R c S.reader) e L' = some k →
    ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
      W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
        ocomp laws (W.rpassWord (cutReaders R c S.reader) L' U')
            (otensor laws (W.transportPath Ch L' f) (readerWord laws (cutReaders R c S.reader) L')) =
          ocomp laws (otensor laws (readerWord laws (cutReaders R c S.reader) L') f)
            (W.rpassWord (cutReaders R c S.reader) L' U)
  hTS : W.TransportStateLaws Ch
  hneu : ∀ (M : List (Fin S.pieces)) (t' : Expr R.signature [] (M.map S.base)) ℓ',
    W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ')
  hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c S.reader a) ≠ 0 →
    W.reach (cutReaders R c S.reader) a e ≠ none
  hFa : ∀ (L' : List (Fin S.pieces)) {k k' : W.Atom}, R.prod k.1 c = k.1 →
    W.trm (cutReaders R c S.reader) k L' = some k' → R.prod k'.1 c = k'.1

end SymPlGH.Paper.EntryForm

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
open scoped Notation.EXT Notation.XGT

set_option hygiene false in
local notation "SCT" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXT).cut e).charts

set_option hygiene false in
local notation "ChUT" => (((EXT).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

set_option maxHeartbeats 4000000 in
include Np rd hδ in
/-- **The laws of a tree state at a class corner** (Theorem 15.20, Steps 3–6, Lemmas 15.16 and 15.17): at a class
corner `e` below a corner `c₀` with positions and carriers, passing the vacua, the readers and their mates, a
whole-lift scalar with the atoms below it closed under the paths of its cut readers, with the projection rule on the
words of wire letters for the realized maps, for the shared data of the slot pieces with the fitted blocks of any
table over lawful readings at the atoms below `e`: the charts of the cut readers (`charts_facts`) carry the whole lifts
(`carriesActual_of_cutPass`), the bent trees of all states are neutral (`neutralMap_bentTree_cutByPass`, as in
`BentCornerPartsMem.neutral`), and the transport laws hold (`transportPath_gap`, `transportStateLaws_of`). -/
theorem BentCornerPartsMem.cornerTreeLaws (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mb tyM)
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e)
    (hT : ∀ a, ocut (Rb) e (rdW a) = rcut (lawsb) e (rdW a))
    (hR : ∀ a, ocut (Rb) e (wireSlotReader (Wb) (lawsb) a) = rcut (lawsb) e (wireSlotReader (Wb) (lawsb) a))
    (hcl : ClosedBelow (WireCell.lifts B.Cw) (wireCornerReaders (Ib) (Wb) (hWb) e) e)
    (hS : (WireCell.lifts B.Cw).Scalar e)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ k : (WireCell.lifts B.Cw).Atom, (WireCell.lifts B.Cw).AtomReading (SCT).ty
      ((WireCell.lifts B.Cw).dim ∘ (SCT).ty) par k)
    (hρT : ∀ k : (WireCell.lifts B.Cw).Atom, (Rb).prod k.1 e = k.1 → (ρT k).Laws) {bound : ℕ}
    (T : (WireCell.lifts B.Cw).StoredTable (CLB) (XGT) (SCT) ((WireCell.lifts B.Cw).dim ∘ (SCT).ty) (fun _ => par) ρT
      bound fun k => (Rb).prod k.1 e = k.1) :
    SymPlGH.Paper.EntryForm.CornerTreeLaws (WireCell.lifts B.Cw)
      (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) e (SCT) (CLB) (XGT) := by
  have hF := Pt.charts_facts rd hδ hav hsupp hMb hV he hT
  have hch := B.obimod_slotChartsAt rd hδ hav hsupp hc e (tyM e he)
  have hW := WireCell.lifts_laws B.hC
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hrb : ∀ a, (Rb).OBimod (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) e a) :=
    obimod_cutReaders hcC (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader
  have hri : ∀ a, ocomp (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) e a) (wireCornerReaders (Ib) (Wb) (hWb) e a) =
      wireCornerReaders (Ib) (Wb) (hWb) e a :=
    cutReaders_idem hcC hcc (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).reader_idem
  have hra : ∀ a, oadj (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) e a) = wireCornerReaders (Ib) (Wb) (hWb) e a :=
    cutReaders_adj hcC (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader hcs
      (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader
  have hM : ∀ a, ocomp (lawsb) (middleCut (lawsb) (wemb ((Ib).datum.slotPieceBase a)) e)
      (ocut (Rb) e ((ChUT).chart a)) = ocut (Rb) e ((ChUT).chart a) := fun a =>
    middleCut_chart_of_reader hcC hR hcc (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader a
      (by have h := reader_chart hF.1 hrb hsnake hri a; rw [hF.2.2.2.2] at h; exact h)
  refine
    { hA := carriesActual_of_cutPass (hc := hcC) (hcR := hR) (hcc := hcc) (hcs := hcs)
        (hrdb := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader)
        (hrdadj := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader) hS hF.2.2.2.1 hch hM hF.2.2.2.2
      hW := hW
      hC := hF.1
      hRd := hF.2.1
      hc := hcC
      hci := hcc
      hcs := hcs
      hpass := hR
      hrb := hrb
      hri := hri
      hra := hra
      snake := hsnake
      hb := hbends
      hlsupp := fun a e' hne => prod_leftSupp_of_reach_ne (V := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) hW
        hF.1 hsnake hF.2.1 hrb a e' hne
      hmul := fun U _ _ hx hy => act_stateMul hW hF.1 U hx hy
      htrp := transportPath_gap hW hrb hri hF.2.1 hra hsnake hF.1
      hTS := transportStateLaws_of hF.1 hW hsnake hF.2.1 hrb hri hra
      hneu := ?_
      hreach := hF.2.2.1
      hFa := fun _ _ _ hk h => hcl h hk }
  intro M t ℓ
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
  have hl : ∀ a, OPhys (lawsb) (PFB) ((EXT).lact a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hr : ∀ a, OPhys (lawsb) (PFB) ((EXT).ract a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hb : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
  have hXg : PhysicalGens (PFB) (XGT) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb hl hr hcup (fun a => (hrd a).2.1)
  have hroot := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hrdS : ∀ a, (WFPB).ORealized R'.ι (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a => by
    have h := LinePlacement.realized_adjoinWire_slotPieceReader hroot (Ib).laws (hWb) a
    rw [adjoinWire_map_slotPieceReader (Ib).laws (hWb) a] at h
    exact h
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hPR : ∀ {T : List (Fin (Rb).letters)} (v : (Rb).OMap [] T), OPinAdj (CLB) (XGT) v →
      (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v))) →
      (Rb).OBimod (lawsb) (ocomp (lawsb) v (oadj (lawsb) v)) → ∀ μ : (Ib).L.K, μ ≠ 0 →
      ocomp (lawsb) (ocomp (lawsb) v (oadj (lawsb) v)) (ocomp (lawsb) v (oadj (lawsb) v)) =
        μ • ocomp (lawsb) v (oadj (lawsb) v) →
      ∀ t, (WireCell.lifts B.Cw).PassesMap t (ocomp (lawsb) v (oadj (lawsb) v)) :=
    fun _ _ hG hbv μ hμ hsq => RecordDatum.RecordVacua.passes_of_vcables B.hY hbv fun w =>
      RecordDatum.RecordVacua.projRule_of_fused_sq B.Fl hw w _ hG hbv μ hμ hsq
  exact neutralMap_bentTree_cutByPass (hc := hcC) (hcR := hR) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
    (hrdadj := hrdadj) hS hF.2.2.2.1 hW hF.1 hparts.1 hparts.2.1 hparts.2.2 hXg
    (fun {_} v => (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v)))) hPR M t ℓ
    (LinePlacement.readerTerm_good hroot R'.iso
    (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal hrdS M t ℓ)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
