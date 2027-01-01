module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRightPinLawSum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceSummedLaw
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedPinsSide
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMatePairingSelf
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The whole turned left action read on pins at the cell's own codes (Lemma 15.17)

Lemma 15.17.

At the cell's own codes, for every corner and every slot piece, the chart of the whole turned left action of the
premises of the host of the cell is read on pins, `∑_s F_s ⊗ P_s` (`rnatBentWholeLactPins`): `F_s` the right
multiplication by the slot twist of the frame product at the pin `s` (the twisted pins of the transported index), `P_s`
the pinned reading at `s` of the whole turned left action of the host on `d ⊗ dᵛ` (`RNatCell.cellWholeLactT`), scaled
by the scale of the contractions, renumbered on the record words along any identification of the fused pair word and of
the host word with record words of the cell. Every slot piece is on the side `true` (`CellBentData.side_eq_true`), so
this is `RNatCell.cellWireCell_wholeFusedLact_pins_side` at the block data of the host of the cell: the field `hW` of
`RNatCell.BentCellPremises.FactorPinsLeft`.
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
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

/-! ### The three parts at the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC Notation.PremC
  Notation.EJ Notation.IbJ_WbJ_etc Notation.hPC_tyKJ Notation.vWJ Notation.wTJ_wFJ_etc

set_option maxHeartbeats 4000000 in
/-- **The whole turned left action read on pins at the cell's own codes** (Lemma 15.17): the field
`hW` of the factor-pin data of the left reader laws. -/
def RNatBentWholeLactPins : Prop :=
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hpiece : B.data.PieceTypes)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
      (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces)
    (hv : vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
    (hu : (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ))),
    wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
        ((PremC).Fl.side dWJ (base := baseWJ) a)) =
      ∑ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι)
          (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map
            X.L.complexEmbedding *ᵥ
            fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
              pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ()) ⊗ₖ
        (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
            RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC)))
              (s, z) (s, y)).submatrix
          (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
          (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
            (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hv))
            (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hu)))) (BIX)

open Lean Elab Tactic Meta in
/-- `pins_close hL a hu hv`: closes the reading of the whole turned left action on pins by `hL` applied to the corner
type, the scale, the host word and the side read off from the goal, the side of the piece `a`, and `hu`, `hv`; the
terms are not elaborated again and the kernel checks the application. -/
local elab "pins_close " hL:term:max a:term:max hu:term:max hv:term:max : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some w := ty.find? (fun e =>
        e.isAppOf `SymPlGH.Evaluation.Odd.Record.RecordDatum.RecordVacua.wholeFusedLact && !e.hasLooseBVars)
      | throwError "pins_close: no whole turned left action in the goal"
    let args := w.getAppArgs
    let n := args.size
    let some dat := ty.find? (fun e =>
        e.isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentInputs.data && !e.hasLooseBVars)
      | throwError "pins_close: no inputs of the host in the goal"
    let eL ← instantiateMVars (← Term.elabTerm hL none)
    let ea ← instantiateMVars (← Term.elabTerm a none)
    let eu ← instantiateMVars (← Term.elabTerm hu none)
    let ev ← instantiateMVars (← Term.elabTerm hv none)
    let hb ← mkAppM `SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentData.side_eq_true #[dat, ea]
    g.assign (mkAppN eL #[args[n-3]!, args[n-4]!, args[n-2]!, args[n-1]!, hb, eu, ev])
    replaceMainGoal []

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The whole turned left action is read on pins at the cell's own codes**, stated inline. -/
theorem rnat_bent_whole_lact_pins_i :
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hpiece : B.data.PieceTypes)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
      (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces)
    (hv : vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
    (hu : (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ))),
    wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
        ((PremC).Fl.side dWJ (base := baseWJ) a)) =
      ∑ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι)
          (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map
            X.L.complexEmbedding *ᵥ
            fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
              pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ()) ⊗ₖ
        (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
            RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC)))
              (s, z) (s, y)).submatrix
          (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
          (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
            (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hv))
            (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hu)))) (BIX) := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  intro hc hpiece hw hc₀ c₀ hc0 hζ a hv hu
  have hL := RNatCell.cellWireCell_wholeFusedLact_pins_side cell (NC) R' X (EJ) hK hO (RNatCell.cellSrcUL cell X) hN
    (hperJ) (RNatCell.cellSrcU_hom cell (NpC) (hperJ)) (RNatCell.cellSrcU_dual_hom cell (NpC) (hperJ))
    (RNatCell.cellSrcUL_emb cell X) hNe hNm hNu (RNatCell.bentCellOrbit cell (NC) R' X (EJ))
    (RNatCell.bentCentreLabels (NC) R' RNatSort.centre X (EJ))
    (fun j => RNatCell.centreCopy (EJ) hK hO (hFJ) (RNatCell.cellBlockRoot cell X) j)
    (fun j => (X.adjoinWireDatum (EJ) false).conj (X.ι (KWC).b_field.choose *
        (X.ι (RNatCell.zWordCode cell).b_field.choose)⁻¹) •
      RNatCell.centreSupp (EJ) hK hO (hFJ) (RNatCell.cellBlockRoot cell X) j (RNatCell.hostDB cell))
    Unit (X.bendWireDatum (EJ) false).unitIncZ (RNatCell.hostDB cell) (RNatCell.cellBlockRoot cell X)
    (X.bendWireDatum (EJ) false).unitSlotInc ⊤ Rr.hcd Rr.hQs
    (RecordDatum.unitIncZ_central (X.bendWireDatum_laws (EJ) false))
    (RecordDatum.unitIncZ_star (X.bendWireDatum_laws (EJ) false))
    (RecordDatum.unitIncZ_idem (X.bendWireDatum_laws (EJ) false))
    (RecordDatum.unitIncZ_letter (X.bendWireDatum_laws (EJ) false)) (RNatCell.cellBlockRoot_spec cell X)
    (RNatCell.bent_hstabm cell (NC) R' (KWC) X (EJ) hK hO)
    (RNatCell.bent_hstabc cell (NC) R' (RNatCell.zWordCode cell) RNatSort.centre hZ X (EJ) hK hO (hFJ)
      (RNatCell.cellBlockRoot cell X))
    (RNatCell.bent_hstabs_host cell (NpC) R' X (EJ) hK hO (RNatCell.zWordCode cell) RNatSort.centre hZ (hFJ))
    (RecordDatum.slotAction_unitIncZ (X.bendWireDatum_laws (EJ) false) ⊤)
    (RecordDatum.unitSlotInc_surj (R := X.bendWireDatum (EJ) false) ⊤) hNB hNC
    (X.adjoinWireDatum_pivotalBends' (EJ) false)
  pins_close hL a hu hv

/-- **The whole turned left action is read on pins at the cell's own codes** (Lemma 15.17). -/
theorem rnatBentWholeLactPins : RNatBentWholeLactPins := by
  kernel_exact @rnat_bent_whole_lact_pins_i

end SymPlGH.Evaluation.Odd.Record
