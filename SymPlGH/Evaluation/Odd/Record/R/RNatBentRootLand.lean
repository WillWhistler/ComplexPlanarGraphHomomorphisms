module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandNaturalsOwn
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentCopyMemberLand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLiveCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePositionsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedMirrorsInstDefs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyLaw
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsCopy
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentBlockScalars
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The landing and the block scalars at the root cuts of the reading atoms (Lemma 15.17)

Lemma 15.17 (the blocks are looked up per member at the root corner
`e = h c_*`, the corner being read as one), Lemma 15.16.

The members of the text are cut by the root `h` of the datum: at an atom `c₀` of the scalars passing the embedded
letters read as one, the landing of the blocks and the scalar readings of the blocks are stated on the pieces cut by
`e = h c₀` (`RNatCell.CellBentData.RootCut`). The root cut is central (`RNatCell.CellBentData.rootCut_central`) and
read as one, so nonzero (`RNatCell.CellBentData.rootCut_ne_zero`). A landing pair of blocks gives the operator data
(`rnatBentCopyMemberOpsRoot_of_land`, through `RNatCell.copyMemberOps_of_landPair`), and the operator data or the
member data of the copy chart law give the block scalars at the root cuts (`rnatBentBlockScalarsRoot_of_ops`,
`rnatBentBlockScalarsRoot_of_copies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 Notation.lawsb_3 Notation.AtI

/-- **The root cuts of the reading atoms** (Lemma 15.17): the elements `e = h c₀` for the root `h` of the
datum and an atom `c₀` of the scalars passing the embedded letters read as one. -/
def CellBentData.RootCut (I : CellBentData Y Np R' X E) (e : (Rb).Reg → X.L.K) : Prop :=
  ∃ c₀ : (Rb).Reg → X.L.K, AtI c₀ ∧ (Rb).prod (Rb).root c₀ = e

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.KWC Notation.FIC Notation.hFC Notation.eC

set_option maxHeartbeats 8000000 in
/-- **The landing data of the live slot pieces at the root cuts of the reading atoms** (Lemma 15.17): as
`RNatBentCopyMemberLand`, with the cut `e = h c₀` of every atom `c₀` read as one by the root `h` in place of `c₀`: at
every live slot piece of `e` a landing pair of blocks on the copy `(L_e ⊗ (A ⊗ B)) Θ` of the range of its cut reader
(`RNatCell.CopyMemberLandPair` at `e`). The vacua are chosen at the cuts. -/
stmt_def RNatBentCopyMemberLandRoot : Prop :=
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
    (_hHZ : cell.CentreCutsTurned L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  ∃ vS : ((X.bendWireDatum (EbC) false).Reg → X.L.K) →
      Fin ((FIC).datum.slotMatePieces) → (BIC).data.cw.vacua.V,
    ∃ (sJ : Fin ((FIC).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    ∀ c₀, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c₀ →
      ∀ (b : Fin (FIC).datum.letters)
        (j : Fin ((FIC).datum.readerCount b)),
        (BIC).data.LiveCut (eC) ((FIC).datum.smPieceAt b (some j)) →
        kapp% (RNatCell.CopyMemberLandPair cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
          RNatSort.centre hZ (hFC) Rr (eC)
          ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
          ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
          (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
          (vS (eC) ((FIC).datum.slotOfPiece
            ((FIC).datum.smPieceAt b (some j)))) rfl

set_option maxHeartbeats 8000000 in
/-- **The operator data of the live slot pieces at the root cuts of the reading atoms** (Lemma 15.17): as
`RNatBentCopyMemberOps`, at the cut `e = h c₀` of every atom `c₀` read as one by the root `h`
(`RNatCell.CopyMemberOps` at `e`). -/
stmt_def RNatBentCopyMemberOpsRoot : Prop :=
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
    (_hHZ : cell.CentreCutsTurned L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  ∃ vS : ((X.bendWireDatum (EbC) false).Reg → X.L.K) →
      Fin ((FIC).datum.slotMatePieces) → (BIC).data.cw.vacua.V,
    ∃ (sJ : Fin ((FIC).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    ∀ c₀, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c₀ →
      ∀ (b : Fin (FIC).datum.letters)
        (j : Fin ((FIC).datum.readerCount b)),
        (BIC).data.LiveCut (eC) ((FIC).datum.smPieceAt b (some j)) →
        kapp% (RNatCell.CopyMemberOps cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
          RNatSort.centre hZ (hFC) Rr (eC)
          ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
          ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
          (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
          (vS (eC) ((FIC).datum.slotOfPiece
            ((FIC).datum.smPieceAt b (some j)))) rfl

set_option maxHeartbeats 8000000 in
/-- **The blocks read as scalars forming a partition of `1` at the root cuts of the reading atoms, at the cell's own
codes** (Lemma 15.17): as `RNatBentBlockScalars`, at the members `e = h c₀` of
`RNatCell.CellBentData.RootCut`. -/
stmt_def RNatBentBlockScalarsRoot : Prop :=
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
    (_hHZ : cell.CentreCutsTurned L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  ∃ vS : ((X.bendWireDatum (EbC) false).Reg → X.L.K) →
      Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
          (BIC).data.cw.vacua.V,
    ∃ (sJ : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    (BIC).data.BlockScalars (BIC).data.RootCut
      (fun c₀ a => vS c₀ ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece a))
      (BIC).data.turnedTL (BIC).data.turnedTR

set_option maxHeartbeats 8000000 in
/-- **The member data of the live slot pieces at the root cuts of the reading atoms for every copy chart law**
(Lemma 15.17): as `RNatBentCopyMembers`, at the cut `e = h c₀` of every atom `c₀` read as one by the root
`h` (`RNatCell.CopyMemberLeaves` at `e`). -/
stmt_def RNatBentCopyMembersRoot : Prop :=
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
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  ∀ ε, RNatCell.CellTurnedCopies cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
      RNatSort.centre hZ (hFC) Rr ε →
  ∃ vS : ((X.bendWireDatum (EbC) false).Reg → X.L.K) →
      Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
          (BIC).data.cw.vacua.V,
    ∃ (sJ : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    ∀ c₀, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c₀ →
      ∀ (b : Fin (X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.letters)
        (j : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.readerCount b)),
        (BIC).data.LiveCut (eC) ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.smPieceAt b
                (some j)) →
        kapp% (RNatCell.CopyMemberLeaves cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
          RNatSort.centre hZ (hFC) Rr ε (eC)
          ((BIC).data.cellPieceA ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.smPieceAt
              b (some j)))
          (vS (eC) ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece
            ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.smPieceAt b (some j))))

end SymPlGH.Evaluation.Odd.Record
