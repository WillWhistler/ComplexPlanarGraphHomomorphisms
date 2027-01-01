module

public import SymPlGH.Paper.Section15StepsTransportCore
public import SymPlGH.Paper.Section15StepsTransportAlong
public import SymPlGH.Evaluation.Odd.Record.EntryBentChartCut
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellsMemClosed

/-!
# Lemmas 15.71 to 15.74 at the cells: the charts of the pieces, the passage through a piece, cuts go to cuts

At every cell of every support pair of a two-power cyclic presentation of finite type (with
conjugation roots), at every record frame of the codes of the cell: the cell premises at the bend
datum with a member relation below the corners (`rnatBentCellsMem`), and at each corner the positions
and carriers of its members (`BentCellPremises.CornerPartsMem`). At every member `e` of a corner the
charts `ch` of the slot pieces cut by `e` are lawful (`LocalCharts.Laws`).

* `LocalCharts.chart_laws`: what the laws of a chart say, in the terms of Lemmas 15.71 and 15.72: `ch`
  respects the product and the unit of the algebra of the piece, `ch^* ch` is the projection of the
  piece cut by its left end projection (15.chartgram) and `ch ch^*` is the corner of the piece
  (15.chartonto), every lift passing `ch`.
* `pieceCharts_at_cells`: **the charts of the pieces exist at the cells with their laws**: at every
  cell and record frame there are cell premises and a member relation such that at every corner and
  every member `e` the charts of the slot pieces cut by `e` are lawful, with the laws of their readers,
  every live reader reaching an atom, and the cut charts are the uncut charts cut by `e`; for every cut
  `k₀` at which the reader of a piece is live there is exactly one cut `k` with `k₀ Θ = Θ k ≠ 0`
  ((T1) for one piece, `cut_transport_piece`); and the passage of every word of lifts through a piece is a
  unitary bimodule map between the two cut products, passed by every lift and commuting with the maps of
  the lifts ((T0), `piecePassage_unitary`); the transport along one piece is a bijection of the cuts live at
  its two ends (`cut_transport_piece_surjective`); (T2) holds along every string from every cut
  (`TransportAlong`, `transport_along_string`); and tensoring with a piece is faithful
  (`PieceTensorFaithful`, `piece_tensor_faithful`).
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
/-- **The charts of the pieces at the cells** (Lemmas 15.71 and 15.72): at every cell and record frame
there are cell premises at the bend datum and a member relation below the corners, satisfying the
member laws and passing the vacua, such that at every corner `c₀` read as `1` there are positions and
carriers at its members, and at every member `e` the charts of the slot pieces cut by `e` are lawful
(`LocalCharts.Laws`, read by `LocalCharts.chart_laws`), with the laws of their readers, every reader
live at an atom reaching an atom, and the cut charts the uncut charts cut by `e`. -/
theorem pieceCharts_at_cells :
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
                (SCE).Laws ∧ (WireCell.lifts B.Cw).ReaderLaws (wireCornerReaders (Ib) (Wb) (hWb) e) ∧
                (∀ (a : Fin (Ib).datum.slotPieces) (k : (WireCell.lifts B.Cw).Atom),
                  ocut (Rb) k.1 (wireCornerReaders (Ib) (Wb) (hWb) e a) ≠ 0 →
                    (WireCell.lifts B.Cw).reach (wireCornerReaders (Ib) (Wb) (hWb) e) a k ≠ none) ∧
                SCE = (ChUE).cutBy e ∧
                (∀ (a : Fin (Ib).datum.slotPieces) (k₀ : (WL).Atom), ocut (Rb) k₀.1 ((RD) a) ≠ 0 →
                  ∃! k : (WL).Atom, ocut (Rb) k₀.1 ((RD) a) = rcut (lawsb) k.1 ((RD) a) ∧
                    rcut (lawsb) k.1 ((RD) a) ≠ 0) ∧
                (∀ (U : List (Fin (Ib).datum.slotPieces)) (k₀ : (WL).Atom),
                  ocut (Rb) k₀.1 (readerWord (lawsb) (RD) U) ≠ 0 →
                  ∃! k : (WL).Atom, ocut (Rb) k₀.1 (readerWord (lawsb) (RD) U) =
                      rcut (lawsb) k.1 (readerWord (lawsb) (RD) U) ∧
                    rcut (lawsb) k.1 (readerWord (lawsb) (RD) U) ≠ 0) ∧
                (∀ (a : Fin (Ib).datum.slotPieces) (k : (WL).Atom), rcut (lawsb) k.1 ((RD) a) ≠ 0 →
                  ∃! k₀ : (WL).Atom, ocut (Rb) k₀.1 ((RD) a) = rcut (lawsb) k.1 ((RD) a)) ∧
                (∀ (Lw : List (Fin (Ib).datum.slotPieces)) (k₀ k : (WL).Atom), (WL).trm (RD) k₀ Lw = some k →
                  TransportAlong (SCE) Lw k₀ k) ∧
                (∀ (a : Fin (Ib).datum.slotPieces) (k₀ k : (WL).Atom), (WL).reach (RD) a k₀ = some k →
                  PieceTensorFaithful (WL) (RD) a k₀ k) ∧
                PiecePassageUnitary (WL) (RD) := by
  intro C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨B, Mb, hMb, hV, hT, -, -, -, -, -, -, hP, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  refine ⟨B, Mb, hMb, hV, fun c₀ hc hζ => ?_⟩
  obtain ⟨tyM, hPt⟩ := hP c₀ hc hζ
  refine ⟨tyM, hPt, fun Pt e he => ?_⟩
  obtain ⟨h1, h2, h3, -, h5⟩ := RNatCell.BentCornerPartsMem.charts_facts rd hδ hav hsupp Pt hMb hV he (hT c₀ e he)
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := RNatCell.MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hrdi : ∀ a, ocomp (lawsb) (wireSlotReader (Wb) (lawsb) a) (wireSlotReader (Wb) (lawsb) a) =
      wireSlotReader (Wb) (lawsb) a := fun a => RecordDatum.readerOfSlot_idem (lawsb) _
  exact ⟨h1, h2, h3, h5, fun a k₀ hk₀ => cut_transport_piece (h3 a k₀ hk₀),
    fun U k₀ hk₀ => cut_transport_string (obimod_cutReaders hcC hrdb) h3 hk₀,
    fun a k hk => cut_transport_piece_surjective (WireCell.lifts_laws B.hC) h3 hk,
    fun Lw k₀ k hk => transport_along_string_core h1 (WireCell.lifts_laws B.hC)
      (adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWb)) h2 (obimod_cutReaders hcC hrdb)
      (cutReaders_idem hcC hcc hrdb hrdi) (cutReaders_adj hcC hrdb hcs hrdadj) hk,
    fun a k₀ k hk => piece_tensor_faithful h1 (WireCell.lifts_laws B.hC)
      (adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWb)) h2 (obimod_cutReaders hcC hrdb)
      (cutReaders_idem hcC hcc hrdb hrdi) (cutReaders_adj hcC hrdb hcs hrdadj) hk,
    piecePassageUnitary_cut (WireCell.lifts_laws B.hC) h2 hrdb hrdi hrdadj hcC hcc hcs⟩

end Cells

end SymPlGH.Paper.Section15Steps
