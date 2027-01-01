module

public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandNaturalsOwn
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommOwn
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentCopyMemberLand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandCutOfUnit
public import SymPlGH.Util.CtorTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandUnitPins
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPinImages
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceReads
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRootPlaceCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceAtomOps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNonzero
public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.LandRefinedCopy
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandColumnReadings
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentPinParts

/-!
# The landing pairs at the unit from the residue of the pin data of the refined pieces (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`).

`RNatBentUnitPinCore`: in the setting of `RNatBentCopyMemberLand`, at every live slot piece and every decomposition
`E_c = K_(i_L, i_R) D^Z_x` of its refined cut, the residue of its pin data (`RNatCell.UnitPinResidue`) at the vacuum
`(i_L, i_R)` of its own place pair and the block `x`, for the slices `root⁻¹ B` of the host action of the centre and
the pin blocks `P_t = B^R_(t_R) B^L_(t_L)` of the head slices at the copied points, read on the first letter. The rest
of the pin data is consumed here (`rnatBentCopyMemberLandUnit_of_core`): the factor `A` is an isometry; the pinned
place cut at `x` is the reading of `D^Z_x` (`cellBent_pinnedPlaceCut_moved`) and fixes the reader
(`fix_reader_of_refinedCut`); the twisted pin of `t` at `(i_L, i_R)` is `R(h_(i_L, t_L)) R(h'_(i_R, t_R))`
(`cellBent_twistedPin_images`), and its part of the reader `(K D^Z Λ)` lies on the joint head block
(`cellBent_pinSupport_head`), which reads as `P_t ⊗ 1` along the matching (`slotWordEquiv_wireSplitG`,
`kronecker_one_submatrix_prod`). The vacuum `CellBentData.vsel` of a live piece is the place pair of every
decomposition of its cut (`HeadsAtOpened.vSel_eq`), the cut being nonzero since the copy of its reader is
(`CellBentData.copies_ne_zero`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L₀}

end RecordDatum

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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.E0C Notation.lawsC Notation.WFPC Notation.KWC Notation.FIC
  Notation.hFC Notation.HostC

set_option maxHeartbeats 8000000 in
/-- **The residue of the pin data of the refined live slot pieces** (Lemma 15.17): as
`RNatBentCopyMemberLandUnit`, with the residue of the pin data of each live slot piece at every decomposition of its
refined cut, at the vacuum of its place pair and the block of its centre place. -/
stmt_def RNatBentUnitPinCore : Prop :=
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
  ∃ (sJ : Fin ((FIC).datum.slotMatePieces) → Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
      ∀ (b : Fin (FIC).datum.letters)
        (j : Fin ((FIC).datum.readerCount b)),
        (BIC).data.rdW ((FIC).datum.smPieceAt b (some j)) ≠ 0 →
        ∀ (hw : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostC).obj)
          (iL : Fin (X.base.slots (Sum.inl false))) (iR : Fin (X.base.slots (Sum.inl true)))
          (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
          H.cut b (H.pieceEquiv b ⟨j.val, j.isLt⟩).2 =
            ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) b iL iR *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf b)) (Sum.inr RNatSort.centre)
                (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
                  (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
                    ((RNatCell.zWordCode cell).a / (hadamardClassScale
                      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
                        chartUnitScale (Fin q) pair.leftSupport))
                    (RNatCell.zWordCode cell).eOf) b) x →
          kapp% (RNatCell.UnitPinResidue cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
            RNatSort.centre hZ (hFC) Rr
            ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
            ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
            (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) (iL, iR) rfl x
            (fun h => (X.L.complexEmbedding (RNatCell.cellBlockRoot cell X))⁻¹ •
                (openedVec (K := (NC).family.code (Sum.inr RNatSort.centre)) ((cellCodes cell Lc) RNatSort.centre).emb
                  (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
                    ((RNatCell.zWordCode cell).a / (hadamardClassScale
                      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
                        chartUnitScale (Fin q) pair.leftSupport))
                    (RNatCell.zWordCode cell).eOf b)
                  (cast (RNatCell.centreH_eq cell (NC) (RNatCell.zWordCode cell) RNatSort.centre hZ).symm h)).submatrix
                  Prod.fst Prod.fst)
            (fun t => (passageBlock ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl true))
                (copiedPt S true) t.2 *
              passageBlock ((pairFirstCarrier (2 ^ s) (NC).V' (NC).W' b).pass (Sum.inl false))
                (copiedPt S false) t.1).submatrix Prod.fst Prod.fst)

open Lean Meta Elab Term in
/-- `residue_data% h`: for `h` a residue of the pin data (`RNatCell.UnitPinResidue …`), the lemma
`RNatCell.unitPinData_of_residue` applied to the arguments of that residue, read off the type of `h`. -/
local elab "residue_data% " r:ident : term => do
  let h ← elabTerm r none
  let t := (← instantiateMVars (← inferType h)).consumeMData
  unless t.isAppOf ``RNatCell.UnitPinResidue do throwError "expected UnitPinResidue, got {t.getAppFn.constName?}"
  let f := Lean.mkConst ``RNatCell.unitPinData_of_residue t.getAppFn.constLevels!
  let ty ← instantiateForall (← inferType f) t.getAppArgs
  let .forallE `hA _ _ _ := ty.consumeMData | throwError "residue parameter mismatch"
  return mkAppN f t.getAppArgs

set_option maxHeartbeats 8000000

end SymPlGH.Evaluation.Odd.Record
