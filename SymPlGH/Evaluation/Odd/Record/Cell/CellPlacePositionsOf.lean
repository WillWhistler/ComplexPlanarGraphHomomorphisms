module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceLift
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceMates
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The place laws in complex form and the mates at the cell from the readings of the blocks
(Lemma 15.17 and Theorem 15.20)

Lemma 15.17 (the positions of `Z` at the two ends of a letter), Lemma 15.17 and Theorem 15.20.

The place laws in complex form (`RNatCell.CellBentData.PlacePositionLaws`) split into the laws of the position vectors
(`CellBentData.PositionVectorLaws`), the bijections of the blocks onto the points and the readings of the turned
actions of the blocks on the live slot pieces (`CellBentData.placePositionLaws_of_parts`). The bijections are needed
only at the live slot pieces: a bijection of the blocks onto the points with the readings at each live piece, and any
bijection elsewhere (the blocks are as many as the points), give the place laws
(`CellBentData.placePositionLaws_of_reads`). The readings do not determine the bijection: a block whose point is not
the position of the piece reads as zero. At the cell's own codes, with vacua chosen through the piece of the slot, the
mirror laws of the turned actions (`RNatBentTurnedMirrors`) and the readings of the blocks
(`RNatBentPlaceReads`) give `RNatBentPlacePositions` (`rnatBentPlacePositions_of_parts`).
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

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc Notation.RMc

set_option hygiene false in
local notation "YPr" a:max => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
    RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]

set_option hygiene false in
local notation "MCPk" => (show Matrix (Fin k' × YPr a) (Fin k' × YPr a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCTk" T:max => (show Matrix (Fin k' × YPr a) (Fin k' × YPr a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T))

open Classical in
/-- **The laws of the position vectors at the host of the cell** (Lemma 15.17): the codes on their whole spaces,
position vectors `PL a c`, `PR a c` of the code of the sort `sJ a`, orthogonal idempotents summing to its unit, fixed
by the star of the code, with images at the slot `i a` in the field of the record, crossing every code and the carrier
of the pair of the left shore as a unit. -/
def CellBentData.PositionVectorLaws (_I : CellBentData Y Np R' X E)
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ) : Prop :=
  (∀ s, (N.family.code s).P = 1) ∧
  (∀ a c c', (N.family.code (sJ a)).m *ᵥ (fun p => PL a c p.1 * PL a c' p.2) = if c = c' then PL a c else 0) ∧
  (∀ a, ∑ c, PL a c = fun h => (N.family.code (sJ a)).η h ()) ∧
  (∀ a c h, ∑ h', (N.family.code (sJ a)).cup h h' * star (PL a c h') = PL a c h) ∧
  (∀ a c t, codeImage R' (sJ a) (i a) (PL a c) t ∈ X.L.complexEmbedding.range) ∧
  (∀ a c, FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC N.family) (N.family.lineCarrier (sJ a))
    (vecCol (PL a c))) ∧
  (∀ a c, MatrixPassNatural (unitCarrierPassage (H := _)) ((frobPairCarrier period N.V' N.W' 0).pass (sJ a))
    (vecCol (PL a c))) ∧
  (∀ a c c', (N.family.code (sJ a)).m *ᵥ (fun p => PR a c p.1 * PR a c' p.2) = if c = c' then PR a c else 0) ∧
  (∀ a, ∑ c, PR a c = fun h => (N.family.code (sJ a)).η h ()) ∧
  (∀ a c h, ∑ h', (N.family.code (sJ a)).cup h h' * star (PR a c h') = PR a c h) ∧
  (∀ a c t, codeImage R' (sJ a) (i a) (PR a c) t ∈ X.L.complexEmbedding.range) ∧
  (∀ a c, FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC N.family) (N.family.lineCarrier (sJ a))
    (vecCol (PR a c))) ∧
  (∀ a c, MatrixPassNatural (unitCarrierPassage (H := _)) ((frobPairCarrier period N.V' N.W' 0).pass (sJ a))
    (vecCol (PR a c)))

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC



/-- **The mirror laws of the turned actions of the blocks at the cell's own codes** (Lemma 15.17 and Theorem 15.20): in
the setting of `RNatBentFrameRest`, the turned actions of the blocks at the host of the cell satisfy the mirror laws
(`RNatCell.CellBentData.TurnedMirrors`). -/
def RNatBentTurnedMirrors : Prop :=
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
  (BIX).data.TurnedMirrors

end SymPlGH.Evaluation.Odd.Record
