module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPhys
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassWhole
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyField
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRuleSorts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSymmHost
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActPRefined
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.Bent.BentOwnCodesD
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRulePin
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedRefinedFrame
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The frame parts of the data of the host of the cell at the cell's own codes (Lemmas 15.16 and 15.17)

Lemmas 15.16, 15.17, 15.19 and 15.24.

At the cell's own codes (`RNatCell.OwnCodesJ`: bridged comparison codes of the cut range, on their sub-codes), at every
record frame with head cuts of the readers of the action of the comparison codes, at the refined readers of the pieces:
* the passages, the projection, the product and the unit of the uncut host are natural for the passages of the extra
  words (`cellNatural_diagPass`, `cellNatural_diagE`, `cellNatural_diagMul`, `cellNatural_diagUnit`), from the bridges
  of the realizations of the full codes (`realizedBridge_of_sortBridge` at the grade code and the code of the centre),
  which the sub-codes keep;
* the sort of the centre carries the code of the centre of the cell (`cell_centre_code`);
* the passages of the uncut host through the wire letters pass the copies of the centre
  (`cellWirePass₀_whole_centreCopy`), from the bimodule property of the copies in their copy cut data;
* the entries of the copies of the centre lie in the field of the record (`centreCopyField_zWord`), from the entries of
  the code of the centre and the coordinates of the resolution and of the opening over the field;
* the copies of the centre and their adjoints are realized at the bend frame (`uRealized_cellCentreCopy`);
* the passages of the vacua of the host through the wire letters and the charts of the blocks are natural, and the
  base cable of the uncut host is natural for the slot twists of the realized charts (`cellNatural_blockPass_diag`,
  `cellNatural_cellChart_diag`, `natW_otwist_cellChartRec_diag`), from the same bridges;
* the two-pair identity of the realized host at every slot move (`host_wireSymm_all`, `host_twoPairSymm`), from the
  double crossing of the uncut host with its slot conjugates (`RNatHostLiftCore`);
* the projection rule on the wire letters (`cellWireCellUnit_projRule_of_pinRule`, with `sortsLeftD_relMixOpened`),
  from the right linearity of the realized strand identity and its cables, the presentation identity at the
  single-lift cables and the rule of the single-lift cables (`RNatBentRuleInputs`); at the sub-codes the pairs are
  adjoined only at the bundle sorts.
So the facts of the copies of the centre and the positions and carriers at every
corner (`RNatBentFrameRest`) give the frame parts and the data of the host of the cell at
every record frame (`rnatBentFrameParts_of_rest`, `rnatBentCellData_of_rest` in `BentFrameWiringParts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped BentInputs

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC_2 Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC RNatCell.Notation.ExtCY_2 RNatCell.Notation.EActY RNatCell.Notation.LiftsY_2 RNatCell.Notation.URealY_2
  RNatCell.Notation.FixY_2 RNatCell.Notation.HutY_2 RNatCell.Notation.StrandY_2 RNatCell.Notation.scR
  RNatCell.Notation.LcR_NR_etc Notation.EJ RNatCell.Notation.EbR

/-- **The double crossing of the uncut host with its slot conjugates at every cell** (Lemma 15.17): the input of
the two-pair symmetry of the uncut host (`host_twoPairSymm`). -/
def RNatHostLiftCore : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
  RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell)

/-- **The inputs of the projection rule at the cell's own codes** (Lemmas 15.16 and 15.17): at the codes
of the cell at the sorts given at their left letters, with bridged comparison codes on their sub-codes, at every
record frame with the readers of the action of `J` over whose field the frame chain and the residues of the cell are
defined, the realized identity of the strand word of the lift `true` and its record cables right linear, the
presentation identity at the single-lift cables and the rule of the single-lift cables (`CellPinRule`). -/
def RNatBentRuleInputs : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Y : RNatCell S C finite) (hper : 2 < 2 ^ s)
  (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j))
  (hB : ∀ j, Y.SortBridged (comp j) hper) (_hJ : Y.CutComp comp)
  (L : CrossLaws (cellCodes Y (LcR))) (J : RNatCell.CellReadersActP Y (cellCodes Y (LcR)) L)
  {Cd : (NR).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NR).charged) (NR).letterSort
    (pointReaders R'.toSlotFrame ((NR).points R') ((NR).readers R')))
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
  (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
  (HL : H.Legs) (LR : H.LegReads HL)
  (_hHA : Y.HeadsAtOpened rfl R' X
    (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
  (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
    (Y.hostDB : X.L.K))
  (_hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NR).G (NR).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range),
  (X.adjoinWireDatum (EbR) false).OLin (X.adjoinWireDatum_laws (EbR) false)
      (RNatCell.realNat Y (NR) R' X (EbR) hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)) ∧
    (∀ l, (X.adjoinWireDatum (EbR) false).OLin (X.adjoinWireDatum_laws (EbR) false)
      (RNatCell.liftCable Y (NR) R' X (EbR) hK hO true l)) ∧
    (∀ x, RNatCell.CellC2SL Y (NR) R' X (EbR) (fun t => (scR t).U) (Y.ownCoordsD hper Hg Hz comp kc Dd)
      (fun t => (cellCodes Y (LcR) t).emb) x) ∧
    (∀ x l, RNatCell.CellPinRule Y (NR) R' (NpR) Y.xfer Y.roots Y.conj Y.keep X (EbR) (fun t => (scR t).U)
      (Y.ownCoordsD hper Hg Hz comp kc Dd) (fun t => (cellCodes Y (LcR) t).emb) x l)

with_proofs_inline
/-- **The facts of the frame parts still to be given at the cell's own codes** (Section 15): at
every placement of the cell's own codes with the code of the centre given at its
left letters, at every record frame with the readers of the action of `J` over whose field the frame chain, the residues
and the resolution of the cell and the entries of the code of the centre are defined, at its minimal available root and
support record, given the naturality of the passages and the structure maps of the uncut host, of the passages and
charts of its blocks and of its base cable for the slot twists of the charts, and the code of the centre
at its sort and the double crossing of the uncut host: the facts of the copies of the centre (`CellBentRest`) whose
premises, with the readers from any projection rule on the
wire letters and the physical vacua so given, have positions and carriers at every corner. -/
def RNatBentFrameRest : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodesJ Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = kapp% (RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper) Hz)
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
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO),
  ∃ Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC),
      ∀ rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t),
      ∀ hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd,
      (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
        ∀ hc : FusedSlotCountsAt B.data.dB X (EbC),
        ∀ hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f),
        ∀ hc₀ : (∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
            (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
          (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).CornerParts) (BIX)

/-- **The facts of the copies of the centre with the member laws** (Lemmas 15.16, 15.17 and 15.24):
as `RNatBentFrameRest`, whose premises have a relation of class corners below the corners satisfying the
member laws, passing the vacua, the readers and their mates, closed and covering the top labels, with the
positions and carriers with types at the class corners. -/
def RNatBentFrameRestMem : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodesJ Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = kapp% (RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper) Hz)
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
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO),
  ∃ Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC),
      ∀ rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t),
      ∀ hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd,
      (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
        ∀ hc : FusedSlotCountsAt B.data.dB X (EbC),
        ∀ hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f),
        ∀ hc₀ : (∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
            (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
          ∃ Mb : _ → _ → Prop, RNatCell.MemberLaws R' X (EbC) Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).MemberVacua Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).ClassMates Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).ClassReaders Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).ClassClosed Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).MemberCover Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).MemberCoverRoot Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).ClassOrth Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).ClassScalar Mb ∧
            (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
            (B.data.physVacua rd hδ hav hsupp hc₀) hc).CornerPartsMem Mb) (BIX)

/-- **The realizations of the codes of the cell at the sorts are bridged** (Lemma 15.17): the grade code and the code
of the centre by their sort bridges, the comparison codes when bridged. -/
theorem RNatCell.cellSorts_realizedBridge_bridged {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)} {S : ChargedSupportInputs D period pair}
    {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (Y : RNatCell S C finite) (hper : 2 < period)
    (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : RNatCell.CellLetterData Y (RNatCell.zWordCode Y) (RNatCell.centreLetterPasses Y))
    (comp : Fin 2 → RNatCell.CellSortCode Y) (hB : ∀ j, Y.SortBridged (comp j) hper) (t : RNatSort) :
    RNatCell.RealizedBridge Y (Y.sortRealized (Y.cellSorts Hg Hz comp t) hper) := by
  cases t with
  | grade => exact RNatCell.realizedBridge_of_sortBridge Y (Y.gradeSortBridge Hg) hper
  | centre => exact RNatCell.realizedBridge_of_sortBridge Y (Y.centreSortBridge Hz) hper
  | comp j => exact hB j

end SymPlGH.Evaluation.Odd.Record
