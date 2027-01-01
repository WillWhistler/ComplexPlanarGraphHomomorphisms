module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandNaturalsOwn
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentLandPinsFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandPinsAssembly
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The landing pairs at the members of a family at the vacua of the pieces, from the output pins (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication by its own lifted block
unit).

At every member `e` of a family `At` of central cuts and live piece, at the vacuum `vSel` of the piece:

* `RNatBentLandOutputLeft`: at every twisted pin a block of the letter carrying the reader beside the pin and the cut,
  with the column the output projection of the slices;
* `RNatBentLandOutputRight`: a right block landing there, independent of the left one (`RNatCell.RootRightLandAt`);
* `RNatBentMemberLandPairAt`: a landing pair of blocks there;
* `rnatBentMemberLandPairAt_of`: the landing pairs from the two and the fix of the cut reader by the pinned place cut
  (`RNatBentLandPinsFix`, `rnatBentLandPinsFix`), through `RNatCell.copyMemberLandPair_cut_of_output`.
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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.KWC Notation.FIC Notation.hFC Notation.HostC
  Notation.vSC Notation.σC


set_option maxHeartbeats 8000000 in
/-- **The left output pins at the members of a family at the vacua of the pieces** (Lemma 15.17): at every
twisted pin `F'_t` of the vacuum `vSel` a block `P` of the letter on which the reader lies beside
`F'_t L_e`, with the column the output projection `(ξ Q(h', t)) A = A P σ_(h')` of the slices. -/
stmt_def RNatBentLandOutputLeft : Prop :=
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
      (BIC).data.LiveCut e ((FIC).datum.smPieceAt b (some j)) →
      ∀ hw : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostC).obj,
      kapp% (RNatCell.RootOutputLeftAt cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) vSC σC

set_option maxHeartbeats 8000000 in
/-- **A right block landing at the members of a family at the vacua of the pieces** (Lemma 15.17): for a
family whose members lie below atoms of the scalars of the whole lifts passing the letters,
some block `k'`, independent of the left block, whose carried right operator fixes the copy. -/
stmt_def RNatBentLandOutputRight : Prop :=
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
    (hAc : ∀ e, At e → (X.bendWireDatum (EbC) false).IsCentral e)
    (hAt : ∀ e, At e → ∃ c, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
        (X.bendWireDatum (EbC) false).prod c e = e),
  ∀ e, At e →
    ∀ (b : Fin (FIC).datum.letters) (j : Fin ((FIC).datum.readerCount b)),
      (BIC).data.LiveCut e ((FIC).datum.smPieceAt b (some j)) →
      ∀ hw : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostC).obj,
      kapp% (RNatCell.RootRightLandAt cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) vSC rfl

set_option maxHeartbeats 8000000 in
/-- **The landing pairs at the members of a family at the vacua of the pieces** (Lemma 15.17). -/
stmt_def RNatBentMemberLandPairAt : Prop :=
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
    (hAc : ∀ e, At e → (X.bendWireDatum (EbC) false).IsCentral e)
    (hAt : ∀ e, At e → ∃ c, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
        (X.bendWireDatum (EbC) false).prod c e = e),
  ∀ e, At e →
    ∀ (b : Fin (FIC).datum.letters) (j : Fin ((FIC).datum.readerCount b)),
      (BIC).data.LiveCut e ((FIC).datum.smPieceAt b (some j)) →
      ∀ hw : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostC).obj,
      kapp% (RNatCell.CopyMemberLandPair cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) vSC rfl

open Lean Meta Elab Term in
/-- `pin_weight_of% h`: the weight `σ` of the pinned place cut, read off the type `RNatCell.RootLandPinsFixAt … σ … …`
of `h`. -/
local elab "pin_weight_of% " h:ident : term => do
  let e ← elabTerm h none
  let t := (← instantiateMVars (← inferType e)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``RNatCell.RootLandPinsFixAt do throwError "not the fixed reader {t.getAppFn.constName?}"
  return t.getAppArgs[t.getAppNumArgs - 3]!

set_option maxHeartbeats 8000000 in
/-- **The landing pairs at the members of a family at the vacua of the pieces from the output pins** (Lemma 15.17). -/
theorem rnatBentMemberLandPairAt_of (hLft : RNatBentLandOutputLeft) (hRgt : RNatBentLandOutputRight) :
    RNatBentMemberLandPairAt := by
  classical
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc hAt e he b j ha hw
  bic_let BI
  have hl0 := kapp% (@hLft) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc hper Hz hLz Cd k' R' X
    hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc e he b j ha hw
  have hr0 := kapp% (@hRgt) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc hper Hz hLz Cd k' R' X
    hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc hAt e he b j ha hw
  have hob1 := kapp% (@rnatBentLandPinsFix) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc hper Hz
    hLz Cd k' R' X hmem H HL LR hHA
    hcnt hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc e he b j hw
  take_parts hob1 => k hD
  have hNs := app_unchecked% (@RNatCell.cellLandNaturals_own) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell Lc hLc L Cd k' R' X (EbC)
  have hX := RecordDatum.WireCell.record_laws (RNatCell.CellBentData.laws BI.data)
  have hpivN := X.adjoinWireDatum_pivotalBends' (EbC) false
  have hsn := RecordDatum.adjoinWire_snake
    (X.fusedBend_snakeSys (EbC).srt (EbC).rs (EbC).readerL)
    (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
      (X.fusedWire_lawsSys (EbC).srt (EbC).rs (EbC).readerL false))
  have hl := kapp% (X.bendWirePair_laws R' (EbC)) hsn hpivN (by kernel_refl)
  kernel_exact (kapp% (app_unchecked% (@RNatCell.copyMemberLandPair_cut_of_output) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO hN
    (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (rest_field% Rr) Rr) hX hNB hNC hNs.1 hNs.2.1
    (RNatCell.cupWire_actual cell) hpivN (X.bendWirePairW R' (EbC) hsn) hl.1
    (RNatCell.HeadsAtOpened.vSel cell H HL LR e ((FIC).datum.smPieceAt b (some j)))
    (by kernel_refl) e (BI.data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
    (BI.data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
    (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) k (pin_weight_of% hD) hl0
    hr0 hD)

end SymPlGH.Evaluation.Odd.Record
