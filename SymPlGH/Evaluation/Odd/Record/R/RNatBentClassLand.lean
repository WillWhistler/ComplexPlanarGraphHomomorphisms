module

public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandNaturalsOwn
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMemberLandCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceRootPlaces
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentLandOutputLeftOf
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The landing, the block scalars and the part readings at the members of a class
(Lemma 15.17)

Lemma 15.17 (the blocks are looked up per member), Lemma 15.24 (the type is fixed along live transport).

The vacuum of a piece is the place pair of the cut of the piece (`RNatCell.HeadsAtOpened.vSel`, Lemma 15.24: the old
slots are in the type). The landing pair at the members (`RNatBentCopyLandClass`) is the landing pair at the vacua
`vSel` from the left output pins and an independent right block (`rnatBentCopyLandClass_of_pairs`,
`rnatBentCopyLandClass_of_right`). The chain from it through the operator data (`RNatBentCopyOpsClass`), the block
scalars (`RNatBentBlockScalarsClass`) and one surviving block (`RNatBentSurvivingBlocksClass`) to the part readings
(`RNatBentPartReadsClass`) is stated for every family `At` of central cuts each below the position of some pair of
copied points, the pair depending on the member (the positions vary along a class), at the vacua `vSel`.
The transport of a class along the readers is `RNatCell.CellBentData.ClassTransport`. The chain to the part readings,
the data of the pieces and the member forms are in `RNatBentClassLandMember`.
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


open Lean Meta Elab Tactic in
/-- `bic_def B`: the inputs of the host of the cell (`RNatCell.CellBentInputs`, as the notation `BIC` builds them)
occurring in the goal, as a local definition `B`. The inputs are read off the goal
and not elaborated again. -/
local elab "bic_def " n:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some a := ty.find? (fun x => x.isAppOfArity `id 2 && !x.hasLooseBVars &&
        (x.getArg! 0).isAppOf ``SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentInputs)
      | throwError "bic_def: no inputs of the host of the cell in the goal"
    let g' ← g.define n.getId (← inferType a) a
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']

open scoped Notation.NC Notation.NpC Notation.EbC Notation.E0C Notation.lawsC Notation.KWC Notation.FIC Notation.hFC
  Notation.vSC_2 Notation.vSB Notation.HostC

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

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.rdW

/-- **The transport of the members of a class along the readers of the slot pieces, read through the mates**
(Lemma 15.17: the transported index is used at the far end): at every member `c₀` and live genuine dual
piece, a member `c₁` of the class with `c₁ Θ = Θ c₀` for the reader `Θ` of the slot piece, read through the mate. -/
def CellBentData.ClassTransport (_I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop) : Prop :=
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smMateAt b j)) ≠ 0 →
    ∃ c₁, At c₁ ∧
    RecordDatum.ocut (Rb) c₀ (RecordDatum.mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) =
      RecordDatum.rcut (lawsb) c₁ (RecordDatum.mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j))))

/-- **A class transported along the readers with the vacuum of the slot of each piece** (Lemma 15.17: a genuine dual
piece is read at the vacuum of the piece of its slot; Lemma 15.24): the transport of the members with a vacuum read
through the slots of the pieces that does not depend on the member. -/
theorem CellBentData.memberMateTransport_of_classTransport (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (w : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (hw : ∀ c c' a, w c a = w c' a) (h : I.ClassTransport At) :
    I.MemberMateTransport At (fun c a => w c ((Ib).datum.slotOfPiece a)) := fun c₀ hc b j ha => by
  have hob1 := h c₀ hc b j ha
  take_parts hob1 => c₁ hob2
  take_parts hob2 => hc₁ heq
  refine kex% c₁ hc₁ heq (?_)
  show w c₀ ((Ib).datum.slotOfPiece ((Ib).datum.smMateAt b j)) =
    w c₁ ((Ib).datum.slotOfPiece ((Ib).datum.smPieceAt b (some j)))
  rw [RecordDatum.slotOfPiece_mateAt, RecordDatum.slotOfPiece_pieceAt]
  exact hw c₀ c₁ _

end RNatCell

end HostData

set_option maxHeartbeats 8000000 in
/-- **The readings of the blocks on the parts of the pieces at the members of a class, at the cell's own codes**
(Lemma 15.17): as `RNatBentPartReads`, at the members of a class. -/
stmt_def RNatBentPartReadsClass : Prop :=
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
    (BIC).data.PartReadsAt At
      (fun c₀ a => vSC c₀ ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece a))
      (BIC).data.turnedTL (BIC).data.turnedTR κ pos

end SymPlGH.Evaluation.Odd.Record
