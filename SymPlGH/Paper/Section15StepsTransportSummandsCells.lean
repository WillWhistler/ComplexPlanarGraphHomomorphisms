module

public import SymPlGH.Paper.Section15StepsTransportCharts
public import SymPlGH.Paper.Section15StepsTransportSummands

/-!
# Lemma 15.75 at the cells: the numbered summands are kept

At every cell and record frame, with the cell premises and member relation of `pieceCharts_at_cells`, at
every corner and every member `e` of it: along every string of slot pieces from a cut `k₀` to a cut `k`,
for every vacuum `v` of the host of the cell, numbered summands `i`, `j` and incidence `d`, the part
`√b⁻¹ (p_i ⊗ p_j)` of the lift at the two numbered summands is passed unchanged by every letter, and the
transport carries it, cut by `k₀`, onto the part at the same two summands cut by `k`, and the projection
onto that part likewise (`numbered_summands_at_cells`).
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
/-- **The numbered summands are kept at the cells** (Lemma 15.75). -/
theorem numbered_summands_at_cells :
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
                ∀ (Lw : List (Fin (Ib).datum.slotPieces)) (k₀ k : (WL).Atom), (WL).trm (RD) k₀ Lw = some k →
                ∀ (v : B.Cw.V) (i j : B.Cw.ι) (d : B.Cw.Inc),
                  (∀ c, (WL).LetterPasses (V := []) (V' := [⟨v, i, j, d⟩]) c
                    (ocast (Rb) rfl (wword_single (W := WL) ⟨v, i, j, d⟩).symm ((WL).unit ⟨v, i, j, d⟩))) ∧
                  tpAlong (SCE) Lw (U := []) (ocut (Rb) k₀.1 (ocast (Rb) rfl
                      (wword_single (W := WL) ⟨v, i, j, d⟩).symm ((WL).unit ⟨v, i, j, d⟩))) =
                    ocut (Rb) k.1 (ocast (Rb) rfl (wword_single (W := WL) ⟨v, i, j, d⟩).symm
                      ((WL).unit ⟨v, i, j, d⟩)) ∧
                  tpAlong (SCE) Lw (ocut (Rb) k₀.1 ((WL).projWord [⟨v, i, j, d⟩])) =
                    ocut (Rb) k.1 ((WL).projWord [⟨v, i, j, d⟩]) := by
  intro C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨B, Mb, hMb, hV, hT, -, -, -, -, -, -, hP, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  refine ⟨B, Mb, hMb, hV, fun c₀ hc hζ => ?_⟩
  obtain ⟨tyM, hPt⟩ := hP c₀ hc hζ
  refine ⟨tyM, hPt, fun Pt e he Lw k₀ k hk v i j d => ?_⟩
  obtain ⟨h1, h2, -, -, -⟩ := RNatCell.BentCornerPartsMem.charts_facts rd hδ hav hsupp Pt hMb hV he (hT c₀ e he)
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := RNatCell.MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hrdi : ∀ a, ocomp (lawsb) (wireSlotReader (Wb) (lawsb) a) (wireSlotReader (Wb) (lawsb) a) =
      wireSlotReader (Wb) (lawsb) a := fun a => RecordDatum.readerOfSlot_idem (lawsb) _
  obtain ⟨-, pu, hu, hp⟩ := vacua_numbered_summands B.Cw.vacua h1 (WireCell.lifts_laws B.hC)
    (adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWb)) h2 (obimod_cutReaders hcC hrdb)
    (cutReaders_idem hcC hcc hrdb hrdi) (cutReaders_adj hcC hrdb hcs hrdadj) hk v i j d
  exact ⟨pu, hu, hp⟩

end Cells

end SymPlGH.Paper.Section15Steps
