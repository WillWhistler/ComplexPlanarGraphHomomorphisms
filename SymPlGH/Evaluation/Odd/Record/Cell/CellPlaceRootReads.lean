module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceSurvivingBlocks
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentBlockScalars
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentRootLand
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The readings of the blocks on the parts of the pieces at the root cuts (Theorem 15.1 and Lemma 15.17)

Lemma 15.17 (the reading `∑_l R(e h_l) ⊗ N_l` of a piece by its parts; one
surviving index per opened copy; the blocks are looked up per member at the root corner `e = h c_*`;
it suffices to check this after the copied relative unit), Theorem 15.1.

The members of the text are the root cuts `e = h c₀` of the reading atoms (`CellBentData.RootCut`). The surviving
block and the readings of the blocks on the parts of the pieces need of a member only that it is central and nonzero:
`CellBentData.SurvivingBlocksAt` and `CellBentData.PartReadsAt` are `SurvivingBlocks` and `PartReads` at the members
of a family `At` of cuts, `survivingBlocksAt_of_blockScalars` and `partReadsAt_of_survivingBlocksAt` their passages.
At the root cuts (central and nonzero, `rootCut_central_of`, `rootCut_ne_zero_of`), at the cell's own codes,
`RNatBentBlockScalarsRoot` gives `RNatBentSurvivingBlocksRoot` (`rnatBentSurvivingBlocksRoot_of_blockScalarsRoot`),
which gives `RNatBentPartReadsRoot` (`rnatBentPartReadsRoot_of_survivingBlocksRoot`).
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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

/-- **One surviving block on every live slot piece at every member of a family of cuts** (Lemma 15.17), for the left and
the right actions, at the vacua chosen. -/
def CellBentData.SurvivingBlocksAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    I.PieceSurvivingBlock c₀ ((Ib).datum.smPieceAt b (some j)) (vsel c₀ ((Ib).datum.smPieceAt b (some j))) TL ∧
    I.PieceSurvivingBlock c₀ ((Ib).datum.smPieceAt b (some j)) (vsel c₀ ((Ib).datum.smPieceAt b (some j))) TR

/-- **One surviving block at the members of a family of central cuts from scalar readings of the blocks**
(Lemma 15.17): a member cutting a live piece is nonzero. -/
theorem CellBentData.survivingBlocksAt_of_blockScalars (I : CellBentData Y Np R' X E) (hI : ImgInField X E)
    (hpos : ∀ b, 0 < (Ib).datum.readerCount b) (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (hAt : ∀ c, At c → (Rb).IsCentral c)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (h : I.BlockScalars At vsel TL TR) :
    I.SurvivingBlocksAt At vsel TL TR := by
  intro c₀ hc b j hne
  have hB := h c₀ hc b j hne
  have h0 : c₀ ≠ 0 := fun h0 => hne (by rw [h0]; exact ocut_zero_left _)
  exact ⟨I.pieceSurvivingBlock_of_scalars hI hpos c₀ h0 (hAt c₀ hc) b j _ TL hB.1,
    I.pieceSurvivingBlock_of_scalars hI hpos c₀ h0 (hAt c₀ hc) b j _ TR hB.2⟩

open Classical in
/-- **The readings of the blocks on the parts of the live slot pieces at the members of a family of cuts**
(Lemma 15.17): as `CellBentData.PartReads`, at the members of `At`. -/
def CellBentData.PartReadsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (κ : Type) [Fintype κ] (pos : Fin (Ib).datum.slotMatePieces → κ) : Prop :=
  (∀ c₀ a, @Fintype.card (I.cw.vacua.ι (vsel c₀ a)) I.hι = Fintype.card κ) ∧
  (∀ c₀, At c₀ → (Rb).IsCentral c₀) ∧
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    I.PieceIndicatorReads c₀ ((Ib).datum.smPieceAt b (some j)) (vsel c₀ ((Ib).datum.smPieceAt b (some j))) TL κ pos ∧
    I.PieceIndicatorReads c₀ ((Ib).datum.smPieceAt b (some j)) (vsel c₀ ((Ib).datum.smPieceAt b (some j))) TR κ pos

/-- **The readings of the blocks on the parts of the pieces from one surviving block at the members of a family of
central cuts** (Lemma 15.17): the points are the labels of the copies of the centre. -/
theorem CellBentData.partReadsAt_of_survivingBlocksAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop) (hcen : ∀ c, At c → (Rb).IsCentral c)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (h : I.SurvivingBlocksAt At vsel TL TR) :
    ∃ pos : Fin (Ib).datum.slotMatePieces → I.ι, I.PartReadsAt At vsel TL TR I.ι pos := by
  obtain ⟨i₀⟩ := I.nonempty_ι
  refine ⟨fun _ => i₀, fun _ _ => rfl, hcen, fun c₀ hc b j hne => ?_⟩
  have hb := h c₀ hc b j hne
  exact ⟨I.pieceIndicatorReads_of_survivingBlock c₀ _ _ TL _ hb.1,
    I.pieceIndicatorReads_of_survivingBlock c₀ _ _ TR _ hb.2⟩

/-- **The roots transported along the readers** (Lemma 15.17: `kΘ^∨e = Θ^∨e`): the least family containing the
root `h` of the datum and closed under transport along the reader of a slot piece, from `h'` to every central,
self-adjoint idempotent `h''` with `h'' Θ_p = Θ_p h'` lying below the position of every pair of copied points that `h'`
lies below (Theorem 15.1: the type, the centre copy included, is fixed along live transport). -/
inductive CellBentData.RootFamily (I : CellBentData Y Np R' X E) : ((Rb).Reg → X.L.K) → Prop
  | root : I.RootFamily (Rb).root
  | transport {h' h'' : (Rb).Reg → X.L.K} (p : Fin (Ib).datum.slotMatePieces) :
      I.RootFamily h' → (Rb).IsCentral h'' → (Rb).star h'' = h'' → (Rb).prod h'' h'' = h'' →
      (∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
        X.complexData.prod (fun a => X.L.complexEmbedding (h' a)) (N.copiedPointPattern R' c.1 c.2) =
            (fun a => X.L.complexEmbedding (h' a)) →
          X.complexData.prod (fun a => X.L.complexEmbedding (h'' a)) (N.copiedPointPattern R' c.1 c.2) =
            fun a => X.L.complexEmbedding (h'' a)) →
      RecordDatum.ocut (Rb) h'' (rdW p) = RecordDatum.rcut (lawsb) h' (rdW p) → I.RootFamily h''

/-- **The members of the root cuts closed under transport along the readers** (Theorem 15.1 and Lemma 15.17): the cuts
`h' c₀` of the reading atoms `c₀` by the transported roots `h'`. The root cuts are members (`rootMember_of_rootCut`). -/
def CellBentData.RootMember (I : CellBentData Y Np R' X E) (e : (Rb).Reg → X.L.K) : Prop :=
  ∃ c₀ h', AtI c₀ ∧ I.RootFamily h' ∧ (Rb).prod h' c₀ = e

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC

set_option maxHeartbeats 8000000 in
/-- **One surviving block at every root cut on the live pieces at the cell's own codes** (Lemma 15.17): as
`RNatBentSurvivingBlocks`, at the root cuts `e = h c₀` of the reading atoms. -/
stmt_def RNatBentSurvivingBlocksRoot : Prop :=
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
    (BIC).data.SurvivingBlocksAt (BIC).data.RootCut
      (fun c₀ a => vS c₀ ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece a))
      (BIC).data.turnedTL (BIC).data.turnedTR

set_option maxHeartbeats 8000000 in
/-- **The readings of the blocks on the parts of the pieces at the root cuts, at the cell's own codes** (Lemma 15.17):
as `RNatBentPartReads`, at the root cuts `e = h c₀` of the reading atoms. -/
stmt_def RNatBentPartReadsRoot : Prop :=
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
    ∃ (κ : Type) (_ : Fintype κ)
    (sJ : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    (pos : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) → κ),
    (BIC).data.PartReadsAt (BIC).data.RootCut
      (fun c₀ a => vS c₀ ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece a))
      (BIC).data.turnedTL (BIC).data.turnedTR κ pos

open Lean Meta Elab Term in
/-- `cod% f`: the codomain of the type of the function `f`, read off from its type. -/
local elab "cod% " f:term:max : term => do
  let e ← elabTerm f none
  synthesizeSyntheticMVarsNoPostponing
  let t ← whnf (← instantiateMVars (← inferType e))
  match t with
  | .forallE _ _ b _ =>
    if b.hasLooseBVars then throwError "cod%: the type of the function is dependent"
    return b
  | _ => throwError "cod%: not a function"

end SymPlGH.Evaluation.Odd.Record
