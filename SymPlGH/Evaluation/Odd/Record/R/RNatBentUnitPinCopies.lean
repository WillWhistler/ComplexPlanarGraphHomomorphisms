module

public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentUnitPinCore
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutWord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPinCut
public import SymPlGH.Evaluation.Odd.Record.PartLandingIdem
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The residue of the pin data of the refined pieces from their copies (Lemma 15.17)

Lemma 15.17 (the `c` component of the operation is the corresponding operation on `S_c^v ⊗_(z_c R) S_c`, zero
on the other middle positions; the diagonal; the copy resolution; different centre points).

`RNatBentUnitPinCopies`: as `RNatBentUnitPinCore`, with the residue of each live slot piece split into its rest
(`RNatCell.UnitPinResidueRest`) and, per joint copy `k` refining the joint head blocks `P_t` of the pair word, the
slice scalars `λ_(t, k)` of the centre action on `P_t E_k` and the copy vector `Σ_a λ_(t, k)(a) e_a` an eigenvector of
the right product of the centre code. The reading of the copies by the central cuts of their own copies follows
(`RNatCell.cellCopyCentralReads_copyVectors_word`), carried to the twisted pins and centre images of the vacuum of
the piece (`CopyCentralReads.transport`, `cellBent_twistedPin_images`, `cellBent_twistedCentreImage`), which gives
`RNatBentUnitPinCore` (`rnatBentUnitPinCore_of_copies`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.E0C Notation.lawsC Notation.WFPC Notation.KWC Notation.FIC
  Notation.hFC Notation.HostC

set_option maxHeartbeats 8000000 in
/-- **The residue of the pin data of the refined live slot pieces from their copies** (Lemma 15.17): as
`RNatBentUnitPinCore`, with the residue split into its rest and the data of the joint copies of each piece. -/
stmt_def RNatBentUnitPinCopies : Prop :=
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
          RNatCell.UnitPinResidueRest cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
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
            ∧
          ∃ (n : ℕ) (E : Fin n → Matrix (WordIdx X.base.letterDim (X.pairOf b))
              (WordIdx X.base.letterDim (X.pairOf b)) ℂ)
            (lam : ((NC).family.code (Sum.inl false)).H × ((NC).family.code (Sum.inl true)).H → Fin n →
              ((NC).family.code (Sum.inr RNatSort.centre)).H → ℂ)
            (co : ((NC).family.code (Sum.inr RNatSort.centre)).H →
              ((NC).family.code (Sum.inl false)).H × ((NC).family.code (Sum.inl true)).H → Fin n → ℂ),
            ∑ k, E k = 1 ∧
            (∀ k t, E k * RNatCell.cellCopiedHeadPinWord R' X b t =
              RNatCell.cellCopiedHeadPinWord R' X b t * E k) ∧
            (∀ t k h, (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf b))
                (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
                (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
                  ((RNatCell.zWordCode cell).a / (hadamardClassScale
                    (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
                      chartUnitScale (Fin q) pair.leftSupport))
                  (RNatCell.zWordCode cell).eOf) b) h)ᴴ *
                (RNatCell.cellCopiedHeadPinWord R' X b t * E k) =
              lam t k h • (RNatCell.cellCopiedHeadPinWord R' X b t * E k)) ∧
            ∀ h t k g', ∑ a, lam t k a * ((NC).family.code (Sum.inr RNatSort.centre)).m g' (a, h) =
              co h t k * lam t k g'

open Lean Meta Elab Tactic in
/-- `rest_goal h`: for `h` the rest of a residue of the pin data (`RNatCell.UnitPinResidueRest …`), close the goal by
`RNatCell.unitPinResidue_of_rest` at the arguments read off the type of `h`, leaving the central reads as the goal. -/
local elab "rest_goal " r:ident : tactic => withMainContext do
  let g ← getMainGoal
  let h ← Term.elabTerm r none
  let t := (← instantiateMVars (← inferType h)).consumeMData
  unless t.isAppOf ``RNatCell.UnitPinResidueRest do
    throwError "expected UnitPinResidueRest, got {t.getAppFn.constName?}"
  let f := Lean.mkConst ``RNatCell.unitPinResidue_of_rest t.getAppFn.constLevels!
  let ty ← instantiateForall (← inferType f) t.getAppArgs
  let .forallE `hr _ _ _ := ty.consumeMData | throwError "residue parameter mismatch"
  let p := mkApp (mkAppN f t.getAppArgs) h
  let .forallE `hc d _ _ := (← inferType p).consumeMData | throwError "expected central reads"
  let ng ← mkFreshExprSyntheticOpaqueMVar d
  g.assign (mkApp p ng)
  replaceMainGoal [ng.mvarId!]

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

end SymPlGH.Evaluation.Odd.Record
