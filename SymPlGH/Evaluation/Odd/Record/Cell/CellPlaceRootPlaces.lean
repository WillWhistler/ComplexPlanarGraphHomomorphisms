module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceMembers
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceRootReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceUnitReads
public import SymPlGH.Evaluation.Odd.Record.PartLandingIdem
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The per-piece position law at the root members (Theorem 15.1 and Lemma 15.17)

Lemma 15.17 (the blocks are looked up per member at the root corner; the
transport `h Y = Y k`), Theorem 15.1 (the type is fixed along live transport while
the support moves per reader), Theorem 15.20.

The members are the cuts `h' c₀` of the reading atoms `c₀` by the roots `h'` transported along the readers
(`RNatCell.CellBentData.RootMember`). They are central idempotents, so self-adjoint
(`CellBentData.rootMember_central_star`), and each lies below its reading atom (`CellBentData.rootMember_below`).
The readings of the blocks on the parts of the pieces at the members give their place readings
(`CellBentData.unitReadsAt_of_partReadsAt`). At the cell's own codes, these readings, with the transport of the members
to the slot pieces of the live genuine dual pieces (`RNatBentPartReadsMember`) and the mirror laws of the turned actions
(`RNatBentTurnedMirrors`), give the per-piece position law at the members (`RNatBentPiecePosLawsMember`,
`rnatBentPiecePosLawsMember_of_partReads`) through the place chain at the members (`CellPlaceMembers`).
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

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4

set_option hygiene false in
local notation "dW" => ((Rb).dual (RecordDatum.wire (R := X.fusedDatum (Eb)) : Fin (Rb).letters) : Fin (Rb).letters)

set_option hygiene false in
local notation "PWc" b:max => (⟨[RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]⟩ :
  RecordDatum.WordCat (lawsb))

open Classical in
/-- **The place readings of the blocks at the members from their readings on the parts of the pieces**
(Lemma 15.17): the members are central. -/
theorem CellBentData.unitReadsAt_of_partReadsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (κ : Type) [Fintype κ] (pos : Fin (Ib).datum.slotMatePieces → κ) (h : I.PartReadsAt At vsel TL TR κ pos) :
    I.UnitReadsAt At vsel TL TR κ pos := by
  refine ⟨h.1, fun c₀ hc b j hne => ?_⟩
  have hL := h.2.2 c₀ hc b j hne
  kernel_exact And.intro (I.pieceUnitReads_of_indicatorReads c₀ (h.2.1 c₀ hc) _ _ TL κ pos hL.1)
    (I.pieceUnitReads_of_indicatorReads c₀ (h.2.1 c₀ hc) _ _ TR κ pos hL.2)

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.KWC Notation.FIC Notation.hFC

set_option maxHeartbeats 8000000 in
/-- **The readings of the blocks on the parts of the pieces at the root members, with the transport of the members,
at the cell's own codes** (Theorem 15.1 and Lemma 15.17): in the setting of `RNatBentFrameRest`, a
vacuum at each slot and member, a sort, a slot and a place of each piece, the readings of the blocks of the vacuum of
the slot of each live piece on its parts at every member of `RNatCell.CellBentData.RootMember`
(`RNatCell.CellBentData.PartReadsAt`), and at every member and live genuine dual piece a member carried to it through
the reader of the slot piece with the same vacuum (`RNatCell.CellBentData.MemberMateTransport`). -/
stmt_def RNatBentPartReadsMember : Prop :=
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
  ∃ vS : ((X.bendWireDatum (EbC) false).Reg → X.L.K) → Fin (FIC).datum.slotMatePieces → (BIC).data.cw.vacua.V,
    ∃ (κ : Type) (_ : Fintype κ) (sJ : Fin (FIC).datum.slotMatePieces → Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))) (pos : Fin (FIC).datum.slotMatePieces → κ),
    (BIC).data.PartReadsAt (BIC).data.RootMember (fun c₀ a => vS c₀ ((FIC).datum.slotOfPiece a))
      (BIC).data.turnedTL (BIC).data.turnedTR κ pos ∧
    (BIC).data.MemberMateTransport (BIC).data.RootMember (fun c₀ a => vS c₀ ((FIC).datum.slotOfPiece a))

set_option maxHeartbeats 8000000 in
/-- **The per-piece position law at the root members at the cell's own codes** (Theorem 15.1 and Lemma 15.17): in the
setting of `RNatBentFrameRest`, a vacuum of each piece at each member with the position law of the turned actions of the
blocks at every member of `RNatCell.CellBentData.RootMember` (`RNatCell.CellBentData.PiecePosLawsMem`). -/
stmt_def RNatBentPiecePosLawsMember : Prop :=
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
  ∃ vsel : ((X.bendWireDatum (EbC) false).Reg → X.L.K) → Fin (FIC).datum.slotMatePieces → (BIC).data.cw.vacua.V,
    (BIC).data.PiecePosLawsMem (BIC).data.RootMember vsel (BIC).data.turnedTL (BIC).data.turnedTR

set_option hygiene false in
local notation "IC" => (bic_of% hP).data

set_option hygiene false in
local notation "VSC" => fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K) (a : Fin (FIC).datum.slotMatePieces) =>
  vS c ((FIC).datum.slotOfPiece a)

end SymPlGH.Evaluation.Odd.Record
