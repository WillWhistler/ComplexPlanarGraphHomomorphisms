module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootTransportsCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotPartsCand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMinimalPosition
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotsCommAt
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotsCommAtRight
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentClassLand
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootClassTypesOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeTurnedCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootClassLand
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLiveCut
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The local transports at the roots of the classes at the cell's own codes

Lemma 15.17 (minimal available projections under the two supports correspond bijectively by
`h Y = Y k`), Lemmas 15.17, 15.18 and 15.24.

At the cell's own codes, every root of the class of a minimal available seed at a reading atom `c₀` transports in
both directions through every piece cut by `c₀` (`RNatBentRootTransports`, the premise `hT` of the class route). By
`CellBentData.rootTransports_of_slotParts` it follows from the data of every slot piece `a` at every candidate
`d = e c₀` of a minimal available `e` (`rnatBentRootSlotParts_of`, through `BentCellPremises.slotPartsAt_candidate`),
at the vacuum `v = vSel` of the piece:
* the position law at `d`: `e` lies below the position of a pair of copied points (`cellBent_exists_position`), so does
  `d` (`cellBent_position_cut`); the part readings at the family `{d}` (`RNatBentPartReadsClass`) give
  the place laws and the selector laws at `d`, and one block of `v` fixes the slot piece on each side
  (`RNatCell.slotPosLaws_of_memberSelectors`);
* the module laws of the whole turned actions (`rnatBentWholeTurnedLaws_cell`);
* the commutation of the reader cut by `d` with the whole turned actions of `v` (`rnatBentSlotsCommLeftAt`,
  `rnatBentSlotsCommRightAt`), `d` being central and passing the vacuum projection of `v`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC
  Notation.IbJ_WbJ_etc_2

set_option hygiene false in
local notation "PremX" => B.data.premises rd hδ hsupp
  (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀) hc

open scoped Notation.PremC

set_option hygiene false in
local notation "wWJ" => (RecordDatum.wire (R := X.fusedDatum (EbC)) : Fin (RbJ).letters)

set_option hygiene false in
local notation "dWJ" => ((RbJ).dual wWJ : Fin (RbJ).letters)

open scoped Notation.baseWJ_rdWJ

set_option hygiene false in
local notation "PckJ" a:max => (RecordDatum.wordRd (lawsbJ) (RecordDatum.oadj (lawsbJ)
    ((PremC).Fl.pieceφ dWJ (PremC).hfl a)) ≫
  RecordDatum.wordRd (lawsbJ) (RecordDatum.ocut (RbJ) e (rdWJ a)) ≫
    RecordDatum.wordRd (lawsbJ) ((PremC).Fl.pieceφ dWJ (PremC).hfl a))

set_option hygiene false in
local notation "vSB" => (fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K)
  (a : Fin (X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) =>
    (RNatCell.HeadsAtOpened.vSel cell H HL LR c a : B.data.cw.vacua.V))

set_option maxHeartbeats 8000000 in
/-- **The local transports at the roots of the classes at the cell's own codes** (Lemmas 15.17 and 15.18): in the
setting of `rnatBentSlotsCommLeftAt`, at every reading atom `c₀` and every minimal available seed `s`, the body of
`RNatCell.CellBentData.RootTransports` at the inputs of the host of the cell. -/
stmt_def RNatBentRootTransports : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    (_hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (c₀ s₀ : (RbJ).Reg → (IbJ).L.K),
    ((RecordDatum.WireCell.lifts B.data.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws B.data.laws)
      (Set.range RecordDatum.wemb)).IsAtom c₀ →
    RecordDatum.MinimalAvail (RbJ) (RNatCell.cellAvail cell (NpC) R' X (EbC)) s₀ →
    B.data.RootTransports c₀ s₀) (BIX)

set_option maxHeartbeats 8000000 in
set_option linter.unusedVariables false in
open Classical in
/-- **The data of the slot pieces at the candidates at inputs of the host of the cell**
(Section 15): at every reading atom `c₀`, every minimal available `e` and every slot piece, the data of the
piece at `e c₀`, from the part readings at `{e c₀}` (the candidate lies below the position of a pair of copied points),
the whole turned laws and the commutation of the cut slot piece with the whole turned actions at its vacuum. -/
theorem rnatBentRootSlotParts_of_at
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
    (_hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hWT : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
      hc).WholeTurnedLaws)
    (hSL : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (e : (RbJ).Reg → (IbJ).L.K) (hcen : (RbJ).IsCentral e) (a : Fin (IbJ).datum.slotMatePieces)
      (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp)
      (hsl : sp.2.val < (IbJ).datum.readerCount sp.1) (v : (PremC).Cw.vacua.V)
      (_ : v = RNatCell.HeadsAtOpened.vSel cell H HL LR e a)
      (_ : RecordDatum.ocut (RbJ) e ((PremC).Cw.vacua.e v) = RecordDatum.rcut (lawsbJ) e ((PremC).Cw.vacua.e v)),
      RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
      ((PremC).Cw.vacua.rH v ◁ PckJ a) ≫
          RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ v (PremC).hH ((PremC).Fl.side dWJ (base := baseWJ) a) =
        RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ v (PremC).hH ((PremC).Fl.side dWJ (base := baseWJ) a) ≫
          PckJ a)
    (hSR : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (e : (RbJ).Reg → (IbJ).L.K) (hcen : (RbJ).IsCentral e) (a : Fin (IbJ).datum.slotMatePieces)
      (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp)
      (hsl : sp.2.val < (IbJ).datum.readerCount sp.1) (v : (PremC).Cw.vacua.V)
      (_ : v = RNatCell.HeadsAtOpened.vSel cell H HL LR e a)
      (_ : RecordDatum.ocut (RbJ) e ((PremC).Cw.vacua.e v) = RecordDatum.rcut (lawsbJ) e ((PremC).Cw.vacua.e v)),
      RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
      (PckJ a ▷ (PremC).Cw.vacua.rH v) ≫
          RecordVacua.wholeFusedRact (PremC).bp (PremC).ξ v (PremC).hH ((PremC).Fl.side dWJ (base := baseWJ) a) =
        RecordVacua.wholeFusedRact (PremC).bp (PremC).ξ v (PremC).hH ((PremC).Fl.side dWJ (base := baseWJ) a) ≫
          PckJ a)
    (hPR : ∀ (At : ((X.bendWireDatum (EbC) false).Reg → X.L.K) → Prop)
      (hAc : ∀ e, At e → (X.bendWireDatum (EbC) false).IsCentral e)
      (hAt : ∀ e, At e → ∃ c, ((RecordDatum.WireCell.lifts B.data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws B.data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
          (X.bendWireDatum (EbC) false).prod c e = e)
      (hposC : ∀ e, At e →
        ∃ cs : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
          X.complexData.prod (fun a => X.L.complexEmbedding (e a)) ((NC).copiedPointPattern R' cs.1 cs.2) =
            fun a => X.L.complexEmbedding (e a)),
        ∃ (κ : Type) (_ : Fintype κ)
      (sJ : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
        Bool ⊕ (NC).τ)
      (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
      (pos : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) → κ),
      B.data.PartReadsAt At
        (fun c₀ a => vSB c₀ ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece a))
        B.data.turnedTL B.data.turnedTR κ pos) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
      ∀ c₀ (hc' : ((RecordDatum.WireCell.lifts (PremC).Cw).scalarLetterAlgebra
          (RecordDatum.WireCell.lifts_laws (PremC).hC) (Set.range RecordDatum.wemb)).IsAtom c₀) (e : (RbJ).Reg → X.L.K),
        RecordDatum.MinimalAvail (RbJ) (RNatCell.cellAvail cell (NpC) R' X (EbC)) e →
        ∀ (b : Fin (IbJ).datum.letters) (j : Fin ((IbJ).datum.readerCount b)),
          (PremC).SlotPartsAt hc' ((RbJ).prod e c₀) ((IbJ).datum.smPieceAt b (some j)) := by
  intro hc hw hc₀ c₁ hc₁ e he b j
  have hW := hWT hc hw hc₀
  obtain ⟨hec, hee⟩ := RNatCell.cellAvail_centralIdem (Y := cell) (Np := NpC) (R' := R') he.1
  have hdC : (RbJ).IsCentral ((RbJ).prod e c₁) :=
    (prod_central_idem (lawsbJ) ⟨hec, hee⟩ ⟨hc₁.1.1.1, hc₁.2.2.1⟩).1
  have hdc : (RbJ).prod ((RbJ).prod e c₁) c₁ = (RbJ).prod e c₁ := by
    kernel_exact ((RbJ).prod_assoc (lawsbJ) e c₁ c₁).trans (congrArg ((RbJ).prod e) hc₁.2.2.1)
  -- the position of the candidate
  obtain ⟨cs, hcs⟩ := RNatCell.cellBent_exists_position cell (NpC) R' X (EbC) hR hE
    (fun c => hNc.central Cd R' c.1 c.2) he
  have hposd := RNatCell.cellBent_position_cut cell R' X (EbC) hR hE hc₁.1.1.1 cs hcs
  -- the part readings at the candidate
  obtain ⟨κ, _, sJ, i, pos, hP⟩ := hPR (fun x => x = (RbJ).prod e c₁)
    (fun x hx => by subst hx; kernel_exact hdC)
    (fun x hx => ⟨c₁, by kernel_exact hc₁, by
      subst hx; kernel_exact (RecordDatum.prod_comm_of_central hc₁.1.1.1 _).trans hdc⟩)
    (fun x hx => ⟨cs, by subst hx; kernel_exact hposd⟩)
  have hI := hHA.imgInField_cell (RNatCell.imgInField_extendedReadersOfOpened X (J R').1.toOpenedCompReaders hmem
    ((J R').2.1 X) hR hE) hR hE
  have hpos' := (fun c => H.refined_readerCount_pos HL (ComplexRecordData.rdim_pos_of_minimalAvailableProj hav) c)
  have hU := RNatCell.CellBentData.unitReadsAt_of_partReadsAt _ _ _ _ _ κ pos hP
  have hRd := RNatCell.CellBentData.placeReadsAt_of_unitReadsAt _ _ _ _ _ sJ i κ pos hU
  have hV := RNatCell.CellBentData.positionVectorLaws_placeUnitVec B.data (hLc.family_P L) sJ i pos
  obtain ⟨σL, σR, hL⟩ := RNatCell.CellBentData.placePositionLawsAt_of_readsAt _ _ _ _ _ sJ i _ _ hV hRd
  obtain ⟨aL, aR, hA⟩ := RNatCell.CellBentData.placeLawsAt_of_positionLawsAt _ _ _ _ _ sJ i _ _ σL σR hL
  have hMS := RNatCell.CellBentData.memberSelectorLaws_of_placeLawsAt _ hI hpos' _
    (fun x hx => by subst hx; kernel_exact hdC)
    (fun x hx => ⟨c₁, by kernel_exact hc₁, by subst hx; kernel_exact hdc⟩) _ _ _ sJ i _ _ aL aR σL σR hA
  letI : ∀ v, Fintype (B.data.cw.vacua.ι v) := fun _ => B.data.hι
  have key := @RNatCell.slotPosLaws_of_memberSelectors _ _ _ _ _ _ _ _ _ _ _ (NpC) _ _ R' X (EbC) B.data.cw
    B.data.laws B.data.fl
    (fun a => X.wireFl_of_not_wire R' (EbC) _ (RecordDatum.not_wire_wemb ((IbJ).datum.smBase a))) _ _
    (fun _ => B.data.hι) _ _ hMS
    ((RbJ).prod e c₁) rfl b j
  -- the slot data at the candidate
  let v : (PremX).Cw.vacua.V := RNatCell.HeadsAtOpened.vSel cell H HL LR ((RbJ).prod e c₁)
    ((IbJ).datum.slotOfPiece ((IbJ).datum.smPieceAt b (some j)))
  refine (PremX).slotPartsAt_candidate rd hδ hsupp hc₁ (by kernel_exact hw) (by kernel_exact he)
    ((IbJ).datum.smPieceAt b (some j)) v
    (by kernel_exact hW v) (fun hVe ha => ?_) (fun hVe ha => ?_) (fun ha => ?_)
  · have r := hSL hc hw hc₀
      ((RbJ).prod e c₁) hdC ((IbJ).datum.smPieceAt b (some j)) ⟨b, (IbJ).datum.slotOfOption b (some j)⟩
      (Equiv.symm_apply_apply _ _) j.isLt _
      (RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR ((RbJ).prod e c₁) ((IbJ).datum.smPieceAt b (some j)))
      (by kernel_exact hVe) ha
    kernel_exact r
  · have r := hSR hc hw hc₀
      ((RbJ).prod e c₁) hdC ((IbJ).datum.smPieceAt b (some j)) ⟨b, (IbJ).datum.slotOfOption b (some j)⟩
      (Equiv.symm_apply_apply _ _) j.isLt _
      (RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR ((RbJ).prod e c₁) ((IbJ).datum.smPieceAt b (some j)))
      (by kernel_exact hVe) ha
    kernel_exact r
  · have hk := key (by kernel_exact ha)
    obtain ⟨⟨pL, hpL⟩, ⟨pR, hpR⟩⟩ := hk
    exact ⟨pL, pR, by kernel_exact hpL, by kernel_exact hpR⟩

set_option maxHeartbeats 1600000 in
/-- **The data of the slot pieces at the candidates at the cell's own codes** (Section 15): at every
reading atom `c₀`, every minimal available `e` and every slot piece, the data of the piece at
`e c₀`, from the part readings at `{e c₀}` (the candidate lies below the position of a pair of copied points), the
whole turned laws and the commutation of the cut slot piece with the whole turned actions at its vacuum. -/
theorem rnatBentRootSlotParts_of (hPR : RNatBentPartReadsClass) : RNatBentRootSlotParts := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  have h₁ := kapp% (@rnatBentWholeTurnedLaws_cell) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc
    @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe
    @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  have h₂ := kapp% (@rnatBentSlotsCommLeftAt) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L
    (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD @hav
    @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  have h₃ := kapp% (@rnatBentSlotsCommRightAt) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L
    (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD @hav
    @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  have h₄ := kapp% (@hPR) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc @hper
    @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ
    @hcore @hNB @hNC @hnat @Rr
  bix_let B
  kernel_exact kapp% (@rnatBentRootSlotParts_of_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell
    @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD
    @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ B h₁ h₂ h₃ h₄

set_option linter.unusedVariables false in
/-- **The local transports at the roots of the classes at inputs of the host of the cell** (Lemmas 15.17 and 15.18):
the slot data at the candidates (`rnatBentRootSlotParts_of`) and `CellBentData.rootTransports_of_slotParts`. -/
theorem rnatBentRootTransports_of_at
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
    (_hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hSP : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
      ∀ c₀ (hc' : ((RecordDatum.WireCell.lifts (PremC).Cw).scalarLetterAlgebra
          (RecordDatum.WireCell.lifts_laws (PremC).hC) (Set.range RecordDatum.wemb)).IsAtom c₀) (e : (RbJ).Reg → X.L.K),
        RecordDatum.MinimalAvail (RbJ) (RNatCell.cellAvail cell (NpC) R' X (EbC)) e →
        ∀ (b : Fin (IbJ).datum.letters) (j : Fin ((IbJ).datum.readerCount b)),
          (PremC).SlotPartsAt hc' ((RbJ).prod e c₀) ((IbJ).datum.smPieceAt b (some j))) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
      (c₀ s₀ : (RbJ).Reg → (IbJ).L.K),
      ((RecordDatum.WireCell.lifts B.data.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws B.data.laws)
        (Set.range RecordDatum.wemb)).IsAtom c₀ →
      RecordDatum.MinimalAvail (RbJ) (RNatCell.cellAvail cell (NpC) R' X (EbC)) s₀ →
      B.data.RootTransports c₀ s₀ := by
  intro hc hw hc₀ c₀ s₀ hc0 hs0
  exact B.data.rootTransports_of_slotParts rd hδ hav hsupp hw hc₀ hc (hSP hc hw hc₀) hc0 hs0

/-- **The local transports at the roots of the classes from the part readings** (Lemmas 15.17 and 15.18): the slot
data at the candidates (`rnatBentRootSlotParts_of`) and `CellBentData.rootTransports_of_slotParts`. -/
theorem rnatBentRootTransports_of (hPR : RNatBentPartReadsClass) : RNatBentRootTransports := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  have h₁ := kapp% (@rnatBentRootSlotParts_of) @hPR @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell
    @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD
    @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  bix_let B
  kernel_exact kapp% (@rnatBentRootTransports_of_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell
    @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD
    @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ B h₁

set_option maxHeartbeats 8000000 in
/-- **The part readings at the members of a family from a right block landing** (Section 15): the
readings at every family of central cuts below reading atoms
(`rnatBentPartReadsAt_of_landRight`); the positions of the pairs are not read. -/
theorem rnatBentPartReadsClass_of_landRight (hR : RNatBentLandOutputRight) : RNatBentPartReadsClass := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR0 hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc hAt _hposC
  kernel_exact kapp% (@rnatBentPartReadsAt_of_landRight) (@hR) q P Rp D s C hs finite roots pair inR inL S cell Lc L
    (@J) hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hK hO hR0 hE hav hsupp hN hNe hNm hNu hZ hcore hNB
    hNC hnat Rr At hAc hAt

end SymPlGH.Evaluation.Odd.Record
