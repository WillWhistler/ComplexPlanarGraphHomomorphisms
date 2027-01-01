module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandPinsFix
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMemberLandCore
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Util.LandApp
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Util.KernelTerms

/-!
# The pinned place cut fixes the cut reader of a live piece at the vacuum of the piece (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication by its own lifted block
unit).

At every member `e` of a family `At` of central cuts and every slot piece, at the vacuum `vSel` of the piece: the
head cut of the piece is `K D^Z_x` with `D^Z_x` the place cut of the centre at the slot `x` of its decomposition
(`CentreCutsTurned`), and the pinned place cut of the block `x` with the slices of the centre action is that place cut
read on the pair word, at every vacuum (`RNatCell.cellBent_pinnedPlaceCut_moved`: the twist by the shift of the
vacuum moves the slot back and forward). So it fixes the reader of the piece (`fix_reader_of_refined`), and, the cut
`e` being central, the cut reader `Θ' = (L_e ⊗ 1) Θ` (`RNatCell.rootLandPinsFixAt_refl`): the place cut conjunct of
`RNatCell.RootLandPinsRestAt` at the identity transport (`RNatBentLandPinsFix`, `rnatBentLandPinsFix`).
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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.E0C Notation.lawsC Notation.KWC Notation.FIC Notation.hFC
  Notation.HostC Notation.vSC

set_option hygiene false in
local notation "vSB" => (RNatCell.HeadsAtOpened.vSel cell H HL LR e ((FIC).datum.smPieceAt b (some j)) :
  BI.data.cw.vacua.V)

open scoped Notation.σC


set_option maxHeartbeats 8000000 in
/-- **The pinned place cut fixes the cut reader of every slot piece at the vacuum of the piece** (Lemma 15.17):
at every member `e` of a family of central cuts, a block `k` whose pinned place cut with the weights
read along the identity fixes `Θ' = (L_e ⊗ 1) Θ`. -/
stmt_def RNatBentLandPinsFix : Prop :=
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (At : ((X.bendWireDatum (EbC) false).Reg → X.L.K) → Prop)
    (hAc : ∀ e, At e → (X.bendWireDatum (EbC) false).IsCentral e),
  ∀ e, At e →
    ∀ (b : Fin (FIC).datum.letters) (j : Fin ((FIC).datum.readerCount b)),
      ∀ hw : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostC).obj,
        ∃ k : (BIC).data.cw.vacua.ι vSC,
          kapp% (RNatCell.RootLandPinsFixAt cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
            RNatSort.centre hZ (hFC) Rr e
            (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) vSC σC
            (Equiv.refl _) k

open Lean Meta Elab Tactic in
/-- The last six parameters of the pin target give the cut, reader, vacuum, weight, permutation and block. -/
local elab "pins_at_refl " hz:term:max hd:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``RNatCell.RootLandPinsFixAt do throwError "expected RootLandPinsFixAt, got {t.getAppFn.constName?}"
  let args := t.getAppArgs
  let n := args.size - 6
  let central ← instantiateMVars (← Term.elabTermAndSynthesize hz none)
  let fixed ← Term.elabTerm hd none
  let f := mkConst ``RNatCell.rootLandPinsFixAt_refl t.getAppFn.constLevels!
  let ps := args.extract 0 n
  let .forallE `v _ _ _ := (← instantiateForall (← inferType f) ps).consumeMData | throwError "bad prefix"
  let last := #[args[n+2]!, args[n+5]!, args[n]!, central, args[n+3]!, args[n+1]!, fixed]
  g.assign (ShareCommon.shareCommon' (mkAppN (mkAppN f ps) last))
  replaceMainGoal []

set_option maxHeartbeats 8000000 in
/-- **The pinned place cut fixes the cut reader of every slot piece at the vacuum of the piece** (Lemma 15.17): the
block is the slot `x` of the centre in the decomposition `K D^Z_x` of the head cut of the piece. -/
theorem rnatBentLandPinsFix : RNatBentLandPinsFix := by
  classical
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc e he b j hw
  bic_let BI
  have hRZ := hHZ hw
  have hob1 := hRZ.2.2.2 b (H.pieceEquiv b ⟨j.val, j.isLt⟩).2
  take_parts hob1 => iL hob2
  take_parts hob2 => iR hob3
  take_parts hob3 => x hcut
  have hrd := ResolvedChargedData.ExtendedReaders.HeadCuts.unitValC_refinedReader_slot H HL LR
    ((FIC).datum.smPieceAt b (some j)) ⟨b, (FIC).datum.slotOfOption b (some j)⟩
    ((FIC).datum.slotMateEquiv_symm_pieceAt b j) j.isLt
  let eP := (RNatCell.cellPieceG (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))).symm.trans
    (RecordDatum.slotWordEquiv
      (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
        (X.fusedWireSys (EbC).srt (EbC).rs (EbC).readerL false))
      ((FIC).datum.slotMateEquiv_symm_pieceAt b j) (ResolvedChargedData.ExtendedReaders.cd (X := X) b))
  have hh : ∀ y₁ y₂, eP (y₁, y₂) = (y₁.1, y₂) := fun y₁ y₂ =>
    (ResolvedChargedData.ExtendedReaders.slotWordEquiv_wireSplitG (EbC)
      ((FIC).datum.smPieceAt b (some j)) ⟨b, (FIC).datum.slotOfOption b (some j)⟩
      ((FIC).datum.slotMateEquiv_symm_pieceAt b j) y₁ y₂).trans rfl
  have hB := fun c => (congrArg (fun M => Matrix.submatrix M eP eP)
      (ResolvedChargedData.placeSlice_centreHostAction (cellCodes cell Lc) L
        (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
          ((RNatCell.zWordCode cell).a / (hadamardClassScale
            (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
          (RNatCell.zWordCode cell).eOf) b c)).trans
    (kronecker_one_submatrix_prod _ eP Prod.fst (Equiv.refl _) hh)
  have hsub := RNatCell.cellBent_pinnedPlaceCut_moved cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe
    hNm hNu RNatSort.centre hZ (rest_field% Rr) Rr rfl vSB x (hRZ.1 b) eP _ hB x
    (RecordDatum.sortLabels_shift_apply (R₀ := X.bendWireDatum (EbC) false) (Sum.inr RNatSort.centre) _ x)
  have hDz₀ := ResolvedChargedData.placeCut_orth X (hRZ.1 b) x x
  have hDz := hDz₀.trans (ite_eq_left rfl)
  let f := Equiv.prodCongr (Equiv.refl (X.bendWireDatum (EbC) false).Reg) eP
  have hΘ : RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)) =
      (ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) b iL iR *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf b)) (Sum.inr RNatSort.centre)
        (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
        (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
          ((RNatCell.zWordCode cell).a / (hadamardClassScale
            (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
          (RNatCell.zWordCode cell).eOf) b) x *
        X.legPairReader (E0C).srt (E0C).rs (E0C).img (E0C).act b (H.pieceEquiv b ⟨j.val, j.isLt⟩).1).submatrix f f := by
    unfold RNatCell.cellReaderCoords
    rw_shared hrd
    rw_shared hcut
    kernel_refl
  have hD := fix_reader_of_refined f _ _
    (X.legPairReader (E0C).srt (E0C).rs (E0C).img (E0C).act b (H.pieceEquiv b ⟨j.val, j.isLt⟩).1) _ _ hΘ
    (hRZ.2.1 b iL iR) hDz (hRZ.2.2.1 b iL iR x) hsub
  refine kex% x ?_
  pins_at_refl (hAc e he) hD

end SymPlGH.Evaluation.Odd.Record
