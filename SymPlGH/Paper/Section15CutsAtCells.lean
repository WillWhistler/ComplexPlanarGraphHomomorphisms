module

public import SymPlGH.Paper.Section15CutsUnderPlaces
public import SymPlGH.Paper.Section15StepsTransportCharts
public import SymPlGH.Paper.Section15PieceSupports

/-!
# Lemma 15.74 ((T1) cuts go to cuts) at the cells

`cutTransport_at_cells`: at every cell of every support pair of a two-power cyclic presentation of finite type (with
conjugation roots), at every record frame, the members `e` below the corners are places passing the slot pieces; the
slot pieces cut by `e` have their two end projections among the realisable projections under `e`, and (T1) holds for
every cut below a minimal realisable projection under `e`, along every string of the cut pieces.

Paper: Lemma 15.74.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 (PieceSupports)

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

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

set_option maxHeartbeats 20000000 in
/-- **Lemma 15.74 ((T1) cuts go to cuts) at the cells**: at every cell and record frame there are cell premises and a
member relation below the corners such that, at every corner `c₀` read as `1` and every member `e` below it (a place
passing the slot pieces), the slot pieces cut by `e` have their end projections among the realisable projections under
`e`, and for any minimal realisable projection `k₀` under `e` and a string `T₁` of the cut pieces running from `k₀` to
`k`, every cut `e₀ ≤ k₀` has exactly one cut `ẽ ≤ k` with `e₀ T₁ = T₁ ẽ ≠ 0`, and `e₀ ↦ ẽ` is a bijection from the
cuts below `k₀` onto the cuts below `k`. -/
theorem cutTransport_at_cells :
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
          ∀ c₀ (_hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC)
              (Set.range wemb)).IsAtom c₀), ∑ i, (Rb).reading i * c₀ i = 1 →
            ∀ (e : (Rb).Reg → (Ib).L.K), Mb c₀ e →
              ∃ Q' Q : Fin (Ib).datum.slotPieces → (Rb).Reg → (Ib).L.K,
                (∀ a, PieceSupports (lawsb) (underPlace (Rb) (AvB) e) ((RD) a) (Q' a) (Q a)) ∧
                ∀ {k₀ k : (Rb).Reg → (Ib).L.K}, (Rb).MinimalAvail (underPlace (Rb) (AvB) e) k₀ →
                  ∀ {U : List (Fin (Ib).datum.slotPieces)},
                    PieceStringRuns (lawsb) (underPlace (Rb) (AvB) e) (RD) k₀ U k →
                    (∀ e₀ : (WL).Atom, (Rb).prod k₀ e₀.1 = e₀.1 →
                      ∃! e' : (WL).Atom, (Rb).prod k e'.1 = e'.1 ∧
                        ocut (Rb) e₀.1 (readerWord (lawsb) (RD) U) = rcut (lawsb) e'.1 (readerWord (lawsb) (RD) U) ∧
                        rcut (lawsb) e'.1 (readerWord (lawsb) (RD) U) ≠ 0) ∧
                    ∃ φ : {e₀ : (WL).Atom // (Rb).prod k₀ e₀.1 = e₀.1} ≃ {e' : (WL).Atom // (Rb).prod k e'.1 = e'.1},
                      ∀ e₀, ocut (Rb) e₀.1.1 (readerWord (lawsb) (RD) U) =
                          rcut (lawsb) (φ e₀).1.1 (readerWord (lawsb) (RD) U) ∧
                        rcut (lawsb) (φ e₀).1.1 (readerWord (lawsb) (RD) U) ≠ 0 := by
  intro C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨B, Mb, hMb, hV, hT, hCR, -, -, -, -, hCS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  refine ⟨B, Mb, hMb, fun c₀ hc hζ e he => ?_⟩
  obtain ⟨tyM, ⟨Pt⟩⟩ := hP c₀ hc hζ
  obtain ⟨h1, h2, h3, -, -⟩ := RNatCell.BentCornerPartsMem.charts_facts rd hδ hav hsupp Pt hMb hV he (hT c₀ e he)
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := RNatCell.MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hrdi : ∀ a, ocomp (lawsb) (wireSlotReader (Wb) (lawsb) a) (wireSlotReader (Wb) (lawsb) a) =
      wireSlotReader (Wb) (lawsb) a := fun a => RecordDatum.readerOfSlot_idem (lawsb) _
  have hAvC : ∀ z, AvB z → (Rb).IsCentral z ∧ (Rb).prod z z = z := fun z hz =>
    FrobNewCodes.Placement.bendAvail_centralIdem hz
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hPr := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hAvS : ∀ z, AvB z → (WL).Scalar z := fun z hz =>
    FrobNewCodes.Placement.bendAdjoin_lifts_scalar_of_avail R' Np cell.xfer cell.roots C cell.conj cell.keep X E rd
      hPr B.hC B.Fl hw B.hreal hz
  have hS0 : ∀ a, ∃ Q' Q, PieceSupports (lawsb) (AvB) (rdW ((Ib).datum.smSlotPiece a)) Q' Q := fun a =>
    SymPlGH.Paper.Section15.exists_slotPieceSupports rd hδ hav hsupp ((Ib).datum.smSlotPiece a)
  choose Q'₀ Q₀ hQ using hS0
  have hS1 : ∀ a, PieceSupports (lawsb) (AvB) (wireSlotReader (Wb) (lawsb) a) (Q'₀ a) (Q₀ a) :=
    pieceSupports_congr (rd₁ := fun a => rdW ((Ib).datum.smSlotPiece a)) (hbW) (hιW) hQ
  have hSc : ∀ a, PieceSupports (lawsb) (underPlace (Rb) (AvB) e) ((RD) a)
      ((Rb).prod e (Q'₀ a)) ((Rb).prod e (Q₀ a)) := fun a =>
    pieceSupports_underPlace hcC hcc hAvC (hCR c₀ e he a) (hS1 a)
  refine ⟨fun a => (Rb).prod e (Q'₀ a), fun a => (Rb).prod e (Q₀ a), hSc, fun {k₀ k} hk₀ {U} hU => ?_⟩
  exact cuts_below_transport h1 (WireCell.lifts_laws B.hC)
    (adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWb)) h2 (obimod_cutReaders hcC hrdb)
    (cutReaders_idem hcC hcc hrdb hrdi) (cutReaders_adj hcC hrdb hcs hrdadj) h3
    (underPlace_centralIdem (lawsb) hcC hcc hAvC)
    (underPlace_mul (lawsb) hcc hAvC (fun x y hx hy => FrobNewCodes.Placement.bendAvail_prod hx hy))
    (underPlace_scalar (hCS c₀ e he).1 hAvS) hSc hk₀ hU

end Cells

end SymPlGH.Paper.Section15Steps
