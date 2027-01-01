module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.DualLetterCoevAdjoint
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentMirrorParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOwnCodesMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMirrorEvalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScaleReal
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMatePairingSelf
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSwapBent
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersMemCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMateSlotWireMem
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The commutation of the genuine dual pieces with the whole turned actions at the members, at the cell's own codes
(Lemmas 15.16, 15.17, 15.23 and 15.24)

Lemmas 15.16, 15.17, 15.23 and 15.24.

As `rnatBentMatesCommLeft_of_mirrorAt`, at the members below the corners: the whole turned actions of the host are
twisted mirrors at every vacuum; the cut genuine dual piece at a member is the mirror of the cut slot piece at the
member to which the mate of the reader carries it (`RNatCell.BentCellPremises.mateSlotsMem_of_wire`); the vacuum of
the genuine dual piece at the member is that of the slot piece at the transported member (the vacuum of a piece
is that of the piece of its slot, `RNatCell.HeadsAtOpened.vSel`, Lemma 15.24: the type is fixed along live transport;
`RNatCell.BentCellPremises.mateVacuaMem_of_const`). With the commutation of the live slot pieces at the members this
gives the commutation of the live genuine dual pieces (`rnatBentMatesCommLeftMem_of_mirrorAt`,
`rnatBentMatesCommRightMem_of_mirrorAt`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs Kronecker

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

/-! ### The twist at the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC Notation.PremC
  Notation.IbZ_WbZ Notation.RbZ_lawsbZ Notation.IbJ_WbJ_etc_2

set_option hygiene false in
local notation "ObC" => RNatCell.bentCellOrbit cell (NC) R' X (EbC)

set_option hygiene false in
local notation "BfBt" => RNatCell.cellWord cell (NC) R' X (EbC)
  (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true)

set_option hygiene false in
local notation "BtBf" => RNatCell.cellWord cell (NC) R' X (EbC)
  (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false)
set_option hygiene false in
local notation "ID" => B.data

set_option hygiene false in
local notation "cwC" => X.cellWireLetter R' (EbC)

set_option hygiene false in
local notation "RbC" => X.bendWireDatum (EbC) false

set_option hygiene false in
local notation "H8C" => [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true), cwC true,
  (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)]

set_option hygiene false in
local notation "dWJ" => ((RbJ).dual (RecordDatum.wire (R := X.fusedDatum (EbC))) : Fin (RbJ).letters)

set_option hygiene false in
local notation "snWJ" => RecordDatum.adjoinWire_snake (X.fusedBend_snakeSys (EbC).srt (EbC).rs (EbC).readerL)
  (hWbJ)

set_option hygiene false in
local notation "P₁J" => RecordDatum.letterSnakePairing (lawsbJ) (snWJ) (dWJ)

set_option hygiene false in
local notation "P₂J" => (RecordDatum.OPairing.dualLetter (lawsbJ) (snWJ) (dWJ) rfl).P


set_option maxHeartbeats 1600000 in
set_option linter.unusedVariables false in
/-- **The commutation with the whole turned left actions at the genuine dual pieces at inputs of the host of
the cell**
(Lemmas 15.16, 15.17 and 15.23): from the mirror of the passages of the blocks,
and the commutation of the live slot pieces with the whole turned right actions. -/
theorem rnatBentMatesCommLeftMem_of_mirrorAt_at
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO)
    (hFR : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X (EbC) Mb)
      (hVac : ∀ c₀ e, Mb c₀ e → ∀ v, RecordDatum.ocut (RbZ) e ((PremC).Cw.vacua.e v) =
        RecordDatum.rcut (lawsbZ) e ((PremC).Cw.vacua.e v))
      (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
      (hpiece : (PremC).PieceTypesMem Mb vsel)
      (hvsel : ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
        vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a),
    (PremC).SlotsCommRightOwnMem Mb vsel hpiece)
    (hpD : ∀ v b, (ID).bp.passD v b =
        RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassD₀ cell (NC) R' X (EbC) (ID).hK (ID).hO b))
    (hpDv : ∀ v b, (ID).bp.passDv v b =
        RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassDv₀ cell (NC) R' X (EbC) (ID).hK (ID).hO b))
    (hpC : ∀ v b, (ID).bp.chart v b =
        RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellChartRec cell (NC) R' X (EbC) (ID).hK (ID).hO b))
    (he : ∀ v : (ID).cw.vacua.V, HEq ((ID).cw.vacua.e v)
        ((ObC).mapAt (lawsC) (RNatCell.cellHostE cell (NC) R' X (EbC) (ID).hK (ID).hO (KWC)) v))
    (hsw : ∀ (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (h₁ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) =
        (ID).cw.vacua.host v)
      (h₂ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) =
        (ID).cw.vacua.host v),
      (RecordDatum.ocast (RbC) (by rw [hH]; rfl) rfl
        (RecordDatum.ocomp (lawsC) ((ID).bp.turnD v false)
          (RecordDatum.otensor (lawsC) (RecordDatum.oid (lawsC) [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual
            (cwC true)]) ((ID).bp.turnD v true)) :
          (RbC).OMap ([cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)] ++ ([cwC true, (RbC).dual
            (cwC true), cwC true, (RbC).dual (cwC true)] ++ [cwC true])) [cwC true]) :
        (RbC).OMap ((ID).cw.vacua.host v ++ [cwC true]) [cwC true]) =
      RecordDatum.ocomp (lawsC) ((ID).cw.vacua.turnedSideRU (ID).bp v hH)
        (RecordDatum.otensor (lawsC) (RecordDatum.ocast (RbC) h₁ h₂
          (RNatCell.cellTwistTheta cell (NC) R' X (EbC) (ID).hK (ID).hO (ObC) v)) (RecordDatum.oid (lawsC) [cwC
            true]))) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X (EbC) Mb)
      (hVac : ∀ c₀ e, Mb c₀ e → ∀ v, RecordDatum.ocut (RbZ) e ((PremC).Cw.vacua.e v) =
        RecordDatum.rcut (lawsbZ) e ((PremC).Cw.vacua.e v))
      (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
      (hpiece : (PremC).PieceTypesMem Mb vsel)
      (hvsel : ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
        vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a),
    (PremC).MatesCommLeftMem Mb vsel hpiece := by
  intro hc hw hc₀ Mb hMb hVac vsel hpiece hvsel
  have hFRi := crossApp% (@hFR) @hc @hw @hc₀ @Mb @hMb @hVac @vsel @hpiece @hvsel
  have hNκ := RNatCell.cellNatural_twist_own cell hLc L R' X (EbC)
  have hNBo := fun b x => RNatCell.cellNatural_blockPass_ownCodes cell hLc L R' X (EbC) b x
  have hNCo := fun b => RNatCell.cellNatural_cellChart_ownCodes cell hLc L R' X (EbC) b
  have hNi := fun b => RNatCell.cellNatural_blockId_ownCodes cell hLc L R' X (EbC) b
  have hEt := fun b => RNatCell.cellVacSelfMate_ownCodes cell hLc L R' X (EbC) (ID).hK (ID).hO b
  have hcX := fun b => RNatCell.cellVacFormCap_ownCodes cell hLc L R' X (EbC) (ID).hK (ID).hO b
  have hGi : ∀ b, _ := fun b =>
    RNatCell.cellPassMirrorEval_ownCodes cell hLc L R' X (EbC) (ID).hK (ID).hO b
  have hHd : ∀ v : (ID).cw.vacua.V, (ID).cw.vacua.host v = H8C := fun v => by kernel_exact (ID).hH
  have hu : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell (NC) R' X (EbC)
      (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell (NC) R' X (EbC) _ _).symm.trans (hHd v).symm
  have hv : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell (NC) R' X (EbC)
      (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell (NC) R' X (EbC) _ _).symm.trans (hHd v).symm
  let Θd : ∀ v : (ID).cw.vacua.V, (RbC).OMap ((ID).cw.vacua.host v) ((ID).cw.vacua.host v) := fun v =>
    RecordDatum.ocast (RbC) (hu v) (hv v) (RNatCell.cellTwistTheta cell (NC) R' X (EbC) (ID).hK (ID).hO (ObC) v)
  have hΘd : ∀ v, HEq (Θd v) (RNatCell.cellTwistTheta cell (NC) R' X (EbC) (ID).hK (ID).hO (ObC) v) := fun v =>
    RecordDatum.heq_ocast _ _ _
  have hξd : Star.star (X.L.complexEmbedding (ID).ξ) = X.L.complexEmbedding (ID).ξ := by
    kernel_exact RNatCell.cellTurnedScale_star cell X
  have hT : ∀ v, (ID).cw.vacua.TurnBlockMirrorSame (ID).bp
      (RecordDatum.OPairing.ofLetter (lawsC) (RNatCell.snake_bend (NC) R' X (EbC)
        (X.adjoinWireDatum_snake R' (EbC))) (cwC true)).P
      (RecordDatum.OPairing.dualLetter (lawsC) (RNatCell.snake_bend (NC) R' X (EbC)
        (X.adjoinWireDatum_snake R' (EbC))) (cwC true) rfl).P v := fun v =>
    (ID).turnBlockMirrorSame_of_parts hNBo hNCo hNi hEt hcX (fun b => by kernel_exact hGi b) (ID).bp (ID).hbp id
      hpD hpDv hpC v
  have hθd := fun v : (ID).cw.vacua.V => crossApp% (RecordDatum.RecordVacua.wordRd_swap_of_ocomp (ID).cw.vacua
      (d := cwC true)) (ID).bp (ID).hbp v (hHd v) (Θd v)
      (RNatCell.obimod_cellTwistTheta cell R' X (EbC) (ID).hK (ID).hO hNκ v (hu v) (hv v))
      (hsw v (hHd v) (hu v) (hv v))
  have hmir := fun v : (ID).cw.vacua.V => crossApp% ((ID).wholeLetterMirrorT_of_parts) hNi hNκ hEt (ID).bp (ID).hbp
    (@id (ID).cw.vacua.V) hξd v (hHd v) (he v) (Θd v) (hΘd v) (hT v) (hθd v)
  have hθE := fun v => (ID).twist_adj_comp_rE hNκ hNe id v (hHd v) (he v) (Θd v) (hΘd v)
  have hside : ∀ a, (PremC).Fl.side (dWJ)
      (base := (wemb ∘ (IbJ).datum.smBase : Fin (IbJ).datum.slotMatePieces → Fin (RbJ).letters)) a = true :=
    fun a => by kernel_exact RNatCell.CellBentData.side_eq_true B.data a
  have hm := (PremC).mateSlotsMem_of_wire (X.fusedBend_snakeSys (EbC).srt (EbC).rs (EbC).readerL)
    (X.fusedBend_standardBendsSys (EbC).srt (EbC).rs (EbC).readerL) (snWJ) (ID).hU.2 (ID).hUL
    (X.obimod_fusedSourceIso R' (EbC) (X.adjoinWireDatum_laws (EbC) false) (ID).hper (ID).h₁ (ID).h₂ (ID).hUL)
    (fun c => by kernel_exact (rfl : X.wireFl R' (EbC) c = X.wireFl R' (EbC) c))
    (fun c => by kernel_exact HEq.refl (X.wireφ R' (EbC) (X.adjoinWireDatum_laws (EbC) false) (ID).UL c))
    (fun a => rfl) Mb hMb
  let θJ : ∀ v : (PremC).Cw.vacua.V, (PremC).Cw.vacua.rH v ⟶ (PremC).Cw.vacua.rH v := fun v => by
    kernel_exact RecordDatum.wordRd (lawsC) (Θd v)
  exact (PremC).matesCommLeftMem_of_twistedMirrorsAt Mb vsel hpiece hMb
    ((PremC).mateVacuaMem_of_const Mb vsel hMb (fun c a => RNatCell.HeadsAtOpened.vSel cell H HL LR c a)
      (fun _ _ _ => rfl) (fun c b j => by
        kernel_exact ((RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR c ((IbJ).datum.smMateAt b j)).symm.trans
          (congrArg (RNatCell.HeadsAtOpened.vSel cell H HL LR c) ((IbJ).datum.slotOfPiece_mateAt b j)))) hvsel)
    (P₁J) (P₂J) θJ
    (fun v => (RecordDatum.wordDagger (lawsbJ)).adjoint (θJ v)) (fun v => by kernel_exact hθE v) hside
    (fun v => by kernel_exact hmir v) hm
    hFRi

set_option maxHeartbeats 1600000 in
/-- **The commutation with the whole turned left actions at the genuine dual pieces at the cell's own codes**
(Lemmas 15.16, 15.17 and 15.23): from the mirror of the passages of the blocks,
and the commutation of the live slot pieces with the whole turned right actions. -/
theorem rnatBentMatesCommLeftMem_of_mirrorAt
    (hFR : RNatBentSlotsCommRightOwnMem) : RNatBentMatesCommLeftMem := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  have h₁ := crossApp% (@hFR) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc
    @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD @hav @hsupp @hN @hNe
    @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  bix_let B
  kernel_exact crossApp% (@rnatBentMatesCommLeftMem_of_mirrorAt_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR
    @inL @S @cell @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO
    @hR @hE @hD @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ B h₁
    (fun (v : (ID).cw.vacua.V) (b : Bool) => Eq.refl ((ID).bp.passD v b))
    (fun (v : (ID).cw.vacua.V) (b : Bool) => Eq.refl ((ID).bp.passDv v b))
    (fun (v : (ID).cw.vacua.V) (b : Bool) => Eq.refl ((ID).bp.chart v b))
    (fun v : (ID).cw.vacua.V => HEq.refl ((ID).cw.vacua.e v))
    (fun (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (_ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) =
        (ID).cw.vacua.host v)
      (_ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) =
        (ID).cw.vacua.host v) =>
      crossApp% (RNatCell.cellTurnedSwap_ocomp (Y := cell) (Np := NpC) (R' := R') (X := X) (E := EbC)) hK hO hN
        (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (hFC) Rr v hH)

set_option maxHeartbeats 1600000 in
set_option linter.unusedVariables false in
/-- **The commutation with the whole turned right actions at the genuine dual pieces at inputs of the host of
the cell**
(Lemmas 15.16, 15.17 and 15.23): from the mirror of the passages of the blocks,
and the commutation of the live slot pieces with the whole turned left actions. -/
theorem rnatBentMatesCommRightMem_of_mirrorAt_at
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO)
    (hFL : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X (EbC) Mb)
      (hVac : ∀ c₀ e, Mb c₀ e → ∀ v, RecordDatum.ocut (RbZ) e ((PremC).Cw.vacua.e v) =
        RecordDatum.rcut (lawsbZ) e ((PremC).Cw.vacua.e v))
      (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
      (hpiece : (PremC).PieceTypesMem Mb vsel)
      (hvsel : ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
        vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a),
    (PremC).SlotsCommLeftOwnMem Mb vsel hpiece)
    (hpD : ∀ v b, (ID).bp.passD v b =
        RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassD₀ cell (NC) R' X (EbC) (ID).hK (ID).hO b))
    (hpDv : ∀ v b, (ID).bp.passDv v b =
        RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassDv₀ cell (NC) R' X (EbC) (ID).hK (ID).hO b))
    (hpC : ∀ v b, (ID).bp.chart v b =
        RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellChartRec cell (NC) R' X (EbC) (ID).hK (ID).hO b))
    (he : ∀ v : (ID).cw.vacua.V, HEq ((ID).cw.vacua.e v)
        ((ObC).mapAt (lawsC) (RNatCell.cellHostE cell (NC) R' X (EbC) (ID).hK (ID).hO (KWC)) v))
    (hsw : ∀ (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (h₁ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) =
        (ID).cw.vacua.host v)
      (h₂ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) =
        (ID).cw.vacua.host v),
      (RecordDatum.ocast (RbC) (by rw [hH]; rfl) rfl
        (RecordDatum.ocomp (lawsC) ((ID).bp.turnD v false)
          (RecordDatum.otensor (lawsC) (RecordDatum.oid (lawsC) [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual
            (cwC true)]) ((ID).bp.turnD v true)) :
          (RbC).OMap ([cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)] ++ ([cwC true, (RbC).dual
            (cwC true), cwC true, (RbC).dual (cwC true)] ++ [cwC true])) [cwC true]) :
        (RbC).OMap ((ID).cw.vacua.host v ++ [cwC true]) [cwC true]) =
      RecordDatum.ocomp (lawsC) ((ID).cw.vacua.turnedSideRU (ID).bp v hH)
        (RecordDatum.otensor (lawsC) (RecordDatum.ocast (RbC) h₁ h₂
          (RNatCell.cellTwistTheta cell (NC) R' X (EbC) (ID).hK (ID).hO (ObC) v)) (RecordDatum.oid (lawsC) [cwC
            true]))) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X (EbC) Mb)
      (hVac : ∀ c₀ e, Mb c₀ e → ∀ v, RecordDatum.ocut (RbZ) e ((PremC).Cw.vacua.e v) =
        RecordDatum.rcut (lawsbZ) e ((PremC).Cw.vacua.e v))
      (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
      (hpiece : (PremC).PieceTypesMem Mb vsel)
      (hvsel : ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
        vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a),
    (PremC).MatesCommRightMem Mb vsel hpiece := by
  intro hc hw hc₀ Mb hMb hVac vsel hpiece hvsel
  have hFLi := crossApp% (@hFL) @hc @hw @hc₀ @Mb @hMb @hVac @vsel @hpiece @hvsel
  have hNκ := RNatCell.cellNatural_twist_own cell hLc L R' X (EbC)
  have hNBo := fun b x => RNatCell.cellNatural_blockPass_ownCodes cell hLc L R' X (EbC) b x
  have hNCo := fun b => RNatCell.cellNatural_cellChart_ownCodes cell hLc L R' X (EbC) b
  have hNi := fun b => RNatCell.cellNatural_blockId_ownCodes cell hLc L R' X (EbC) b
  have hEt := fun b => RNatCell.cellVacSelfMate_ownCodes cell hLc L R' X (EbC) (ID).hK (ID).hO b
  have hcX := fun b => RNatCell.cellVacFormCap_ownCodes cell hLc L R' X (EbC) (ID).hK (ID).hO b
  have hGi : ∀ b, _ := fun b =>
    RNatCell.cellPassMirrorEval_ownCodes cell hLc L R' X (EbC) (ID).hK (ID).hO b
  have hHd : ∀ v : (ID).cw.vacua.V, (ID).cw.vacua.host v = H8C := fun v => by kernel_exact (ID).hH
  have hu : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell (NC) R' X (EbC)
      (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell (NC) R' X (EbC) _ _).symm.trans (hHd v).symm
  have hv : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell (NC) R' X (EbC)
      (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell (NC) R' X (EbC) _ _).symm.trans (hHd v).symm
  let Θd : ∀ v : (ID).cw.vacua.V, (RbC).OMap ((ID).cw.vacua.host v) ((ID).cw.vacua.host v) := fun v =>
    RecordDatum.ocast (RbC) (hu v) (hv v) (RNatCell.cellTwistTheta cell (NC) R' X (EbC) (ID).hK (ID).hO (ObC) v)
  have hΘd : ∀ v, HEq (Θd v) (RNatCell.cellTwistTheta cell (NC) R' X (EbC) (ID).hK (ID).hO (ObC) v) := fun v =>
    RecordDatum.heq_ocast _ _ _
  have hξd : Star.star (X.L.complexEmbedding (ID).ξ) = X.L.complexEmbedding (ID).ξ := by
    kernel_exact RNatCell.cellTurnedScale_star cell X
  have hT : ∀ v, (ID).cw.vacua.TurnBlockMirrorSame (ID).bp
      (RecordDatum.OPairing.ofLetter (lawsC) (RNatCell.snake_bend (NC) R' X (EbC)
        (X.adjoinWireDatum_snake R' (EbC))) (cwC true)).P
      (RecordDatum.OPairing.dualLetter (lawsC) (RNatCell.snake_bend (NC) R' X (EbC)
        (X.adjoinWireDatum_snake R' (EbC))) (cwC true) rfl).P v := fun v =>
    (ID).turnBlockMirrorSame_of_parts hNBo hNCo hNi hEt hcX (fun b => by kernel_exact hGi b) (ID).bp (ID).hbp id
      hpD hpDv hpC v
  have hθd := fun v : (ID).cw.vacua.V => crossApp% (RecordDatum.RecordVacua.wordRd_swap_of_ocomp (ID).cw.vacua
      (d := cwC true)) (ID).bp (ID).hbp v (hHd v) (Θd v)
      (RNatCell.obimod_cellTwistTheta cell R' X (EbC) (ID).hK (ID).hO hNκ v (hu v) (hv v))
      (hsw v (hHd v) (hu v) (hv v))
  have hmir := fun v : (ID).cw.vacua.V => crossApp% ((ID).wholeLetterMirrorT_of_parts) hNi hNκ hEt (ID).bp (ID).hbp
    (@id (ID).cw.vacua.V) hξd v (hHd v) (he v) (Θd v) (hΘd v) (hT v) (hθd v)
  have hside : ∀ a, (PremC).Fl.side (dWJ)
      (base := (wemb ∘ (IbJ).datum.smBase : Fin (IbJ).datum.slotMatePieces → Fin (RbJ).letters)) a = true :=
    fun a => by kernel_exact RNatCell.CellBentData.side_eq_true B.data a
  have hm := (PremC).mateSlotsMem_of_wire (X.fusedBend_snakeSys (EbC).srt (EbC).rs (EbC).readerL)
    (X.fusedBend_standardBendsSys (EbC).srt (EbC).rs (EbC).readerL) (snWJ) (ID).hU.2 (ID).hUL
    (X.obimod_fusedSourceIso R' (EbC) (X.adjoinWireDatum_laws (EbC) false) (ID).hper (ID).h₁ (ID).h₂ (ID).hUL)
    (fun c => by kernel_exact (rfl : X.wireFl R' (EbC) c = X.wireFl R' (EbC) c))
    (fun c => by kernel_exact HEq.refl (X.wireφ R' (EbC) (X.adjoinWireDatum_laws (EbC) false) (ID).UL c))
    (fun a => rfl) Mb hMb
  let θJ : ∀ v : (PremC).Cw.vacua.V, (PremC).Cw.vacua.rH v ⟶ (PremC).Cw.vacua.rH v := fun v => by
    kernel_exact RecordDatum.wordRd (lawsC) (Θd v)
  have hpJ : (RbJ).PivotalBends' := by kernel_exact X.adjoinWireDatum_pivotalBends' (EbC) false
  exact (PremC).matesCommRightMem_of_twistedMirrorsAt Mb vsel hpiece hMb
    ((PremC).mateVacuaMem_of_const Mb vsel hMb (fun c a => RNatCell.HeadsAtOpened.vSel cell H HL LR c a)
      (fun _ _ _ => rfl) (fun c b j => by
        kernel_exact ((RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR c ((IbJ).datum.smMateAt b j)).symm.trans
          (congrArg (RNatCell.HeadsAtOpened.vSel cell H HL LR c) ((IbJ).datum.slotOfPiece_mateAt b j)))) hvsel)
    (P₁J) (P₂J)
    (RecordDatum.OPairing.ofLetter_coevaluation_adjoint (lawsbJ) hpJ (snWJ) (dWJ) rfl)
    (RecordDatum.OPairing.dualLetter_coevaluation_adjoint (lawsbJ) hpJ (snWJ) (dWJ) rfl) θJ hside
    (fun v => by kernel_exact hmir v) hm
    hFLi

set_option maxHeartbeats 1600000 in
/-- **The commutation with the whole turned right actions at the genuine dual pieces at the cell's own codes**
(Lemmas 15.16, 15.17 and 15.23): from the mirror of the passages of the blocks,
and the commutation of the live slot pieces with the whole turned left actions. -/
theorem rnatBentMatesCommRightMem_of_mirrorAt
    (hFL : RNatBentSlotsCommLeftOwnMem) : RNatBentMatesCommRightMem := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  have h₁ := crossApp% (@hFL) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc
    @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD @hav @hsupp @hN @hNe
    @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  bix_let B
  kernel_exact crossApp% (@rnatBentMatesCommRightMem_of_mirrorAt_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR
    @inL @S @cell @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO
    @hR @hE @hD @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ B h₁
    (fun (v : (ID).cw.vacua.V) (b : Bool) => Eq.refl ((ID).bp.passD v b))
    (fun (v : (ID).cw.vacua.V) (b : Bool) => Eq.refl ((ID).bp.passDv v b))
    (fun (v : (ID).cw.vacua.V) (b : Bool) => Eq.refl ((ID).bp.chart v b))
    (fun v : (ID).cw.vacua.V => HEq.refl ((ID).cw.vacua.e v))
    (fun (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (_ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) =
        (ID).cw.vacua.host v)
      (_ : RNatCell.cellWord cell (NC) R' X (EbC) (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) =
        (ID).cw.vacua.host v) =>
      crossApp% (RNatCell.cellTurnedSwap_ocomp (Y := cell) (Np := NpC) (R' := R') (X := X) (E := EbC)) hK hO hN
        (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (hFC) Rr v hH)

end SymPlGH.Evaluation.Odd.Record
