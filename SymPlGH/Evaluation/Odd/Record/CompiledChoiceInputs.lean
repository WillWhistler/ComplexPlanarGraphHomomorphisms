module

public import SymPlGH.Evaluation.Odd.Record.CompiledSupport
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurned
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurnedComm
public import SymPlGH.Evaluation.Odd.Codes.FrobFamilyEntries
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.FrobFusedFrame
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameSlot
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.GoodExpand
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCode
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCapCompile
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepFamily
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays
public import SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.AlgebraAtomSplit
public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr
public import SymPlGH.Geometry.PlaneTreeTwoProgram
public import SymPlGH.Geometry.ContourPrograms
public import SymPlGH.Evaluation.Odd.Record.RankedReadersAct
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJOuterSquare
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputs
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterUnits
public import SymPlGH.Evaluation.Odd.Chains.CornerHost
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMidSquare
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddle
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.CompJPinSquare
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyField
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCounts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderPieces
public import SymPlGH.Evaluation.Odd.Record.ReaderPiecesCounts
public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpened
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsField
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.LegsX.CompiledSupportSys
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.LegsCentreSelector
public import SymPlGH.Evaluation.Odd.Record.LegsSecondComparison

/-!
# One compilation with its support data at every support pair, from the codes of the verification component

Lemmas 15.18, 15.24, 15.19 and 15.23 and the choice of the root, Lemmas 15.23, 15.17, 13.19, 13.25, 13.27 and 17.24.

At a support pair the record datum of Theorem 15.1 is the fused leg-expanded charged datum over the regular frame of
the old codes and the new codes of the verification component (Lemma 15.17: the old codes, the grade code, `Z` and `J`
open together by one regular algebra `R`). Its compilation is the fused table compilation of a plane tree program of
the odd contexts, capped by the genuine dualities (`ResolvedChargedData.rnatCompilation`): its expressions are read
tree states followed by cap systems of letter caps, its caps natural, and every coupon of every expression has an
adjoint expression (`ResolvedChargedData.rnatAdjointsAt`, Lemma 15.23).

The root is chosen as in Theorem 15.1 with the position first: the copied-point pattern of the cell's slot pair
`(l₀, r₀)` is a nonzero available projection of `R` when it is central, and the root is a minimal nonzero available
projection below it (`RNatFrameFacts`); the slots of the cell in the regular
frame are `RNatCell.cellFrameSlot`.

So the frontier input `AtCompiledChoicePos` follows from three inputs (`atCompiledChoicePos_of`):

* `RNatPlacement`: at every support pair, a cell and new codes of Section 13 with a placement on the local palette
  that are the codes of the verification component at the cell (`RNatCodes`);
* `RNatEntry`: at every record frame of these codes, the parts of Lemma 15.24 of the fused inputs for every top
  label (`EntryLabelParts`, Lemmas 15.17 and 15.24);
* `RNatCapTests`: at every record frame of these codes, programs deciding the cap test and the kernel test of the
  compilation on the record legs (`CapTestPhysPrograms`, Lemma 15.23).

The codes at every cell, the parts of the complete entries and the programs of the cap tests are collected in
`CompiledChoiceOpenInputs` (`atCompiledChoicePos_of_openInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

/-! ## The root and the letter caps -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The root of a datum with its laws is self-adjoint** (Theorem 15.1: the root is a central idempotent). -/
theorem star_root_of_laws (laws : R.Laws) : R.star R.root = R.root :=
  star_eq_of_centralIdem laws laws.root_central laws.root_idem

end RecordDatum

/-! ## The compilation at the fused datum -/

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ j, Fin (X.base.slots (srt j)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
  (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws)

end ResolvedChargedData

/-! ## The codes of the verification component and the record frame at a cell -/

section Cell

open PhysicalFrame

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **Ranked readers of the comparison codes of a cell acting by legs** (Lemma 15.17): ranked readers of
the rank of the block dimension of the cell at the places of a resolution, the places passing the opened strand
literally, with positions at the points of the code of the centre, whose action is the action of the points by the
legs of an actual chart (`RNatCell.ActsByLegs`). -/
structure RNatCell.LegsRankedReaders (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k) extends
    OpenedRankedReaders Dt L R' (placesPass Cd k) (Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) cell.hostDB
    where
  /-- The action is the action of the points by the legs of an actual chart. -/
  legs : cell.ActsByLegs L ρ

/-- **The constant of the dimension counts of the head pieces at a cell** (for Lemma 15.17): the block
dimension of the host of the cell. -/
abbrev RNatCell.countScale (cell : RNatCell S C finite) : ℕ := cell.hostDB

/-- **The dimension counts of the head pieces of the readers of the comparison codes**
(Lemmas 15.17 and 15.16): at every frame resolution and resolved charged datum whose field holds the
opened readers of the
action `J` of the comparison codes at the places of the frame and the entries of the products of the head cuts of the
old codes at their copied points and a finite set of further algebraic numbers at the frame (Section 15), with their
right linearity, and whose fused datum has its central
idempotents read from the field (Section 15), head cuts of the pair words with the legs of their places read
on their legs, the head cuts and legs of the frame at the cell (`RNatCell.HeadsAtOpened`), whose pieces
`E_c Θ_i` each have the dimension counts `d_B`, refined at the copied points by the turned action of the centre
(`RNatCell.CentreCutsTurned`), whose place cuts commute with the readers (`RNatCell.CentreCutsTurnedComm`). -/
def FusedHeadPieceCounts (cell : RNatCell S C finite) (dB : ℕ) {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ} {R₀ : Cd₀.FrameResolution k₀}
    (J : OpenedCompReaders Dt L R₀) : Prop :=
  ∃ Zc : ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ}, Cd.FrameResolution k' → Finset ℂ,
  (∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k'),
    (∀ t i, IsAlgebraic ℚ (R'.ι t i)) → ∀ z ∈ Zc Cd R', IsAlgebraic ℚ z) ∧
  ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J.atFrame R') j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L)) X.imgJ
        (X.actJ (J.atFrame R')))
    (_hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := Dt) (L := L) R' (copiedPt S),
      z ∈ X.L.complexEmbedding.range)
    (_hfieldZ : ∀ z ∈ Zc Cd R', z ∈ X.L.complexEmbedding.range)
    (_hCI : (X.fusedInputsSys (X.extendedReadersOfOpened (J.atFrame R') hmem hright).srt
      (X.extendedReadersOfOpened (J.atFrame R') hmem hright).rs
      (X.extendedReadersOfOpened (J.atFrame R') hmem hright).readerL
      (X.extendedReadersOfOpened (J.atFrame R') hmem hright).readerLaws).datum.CentralIdemsFromField
      (X.fusedInputsSys (X.extendedReadersOfOpened (J.atFrame R') hmem hright).srt
        (X.extendedReadersOfOpened (J.atFrame R') hmem hright).rs
        (X.extendedReadersOfOpened (J.atFrame R') hmem hright).readerL
        (X.extendedReadersOfOpened (J.atFrame R') hmem hright).readerLaws).laws),
    ∃ (H : (X.extendedReadersOfOpened (J.atFrame R') hmem hright).HeadCuts) (HL : H.Legs) (LR : H.LegReads HL),
      ((X.extendedReadersOfOpened (J.atFrame R') hmem hright).headPieces H).CountsAt
        (dB : (X.fusedInputsSys (X.extendedReadersOfOpened (J.atFrame R') hmem hright).srt
          (X.extendedReadersOfOpened (J.atFrame R') hmem hright).rs
          (X.extendedReadersOfOpened (J.atFrame R') hmem hright).readerL
          (X.extendedReadersOfOpened (J.atFrame R') hmem hright).readerLaws).L.K) ∧
      cell.HeadsAtOpened rfl R' X (X.extendedReadersOfOpened (J.atFrame R') hmem hright) H HL LR ∧
      cell.CentreCutsTurned L H ∧ cell.CentreCutsTurnedComm L H

/-- **Readers of the comparison codes of a cell acting by legs** (Lemma 15.17): readers at the places
of a resolution whose action is the action of the points by the legs of an actual chart, on which the centre selects
(`RNatCell.LegsCentreSelector`) and which compares on the second leg (`RNatCell.LegsSecondComparison`). -/
structure RNatCell.LegsCompReaders (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k) extends
    OpenedCompReaders Dt L R' where
  /-- The action is the action of the points by the legs of an actual chart. -/
  legs : cell.ActsByLegs L ρ
  /-- The centre selects on the readers of the action. -/
  sel : cell.LegsCentreSelector L R' ρ
  /-- The action compares on the second leg with the passage of the centre through the first letter. -/
  second : cell.LegsSecondComparison L ρ

/-- **The readers of the comparison codes of a cell at the places of every frame, with the counts of their head
pieces** (for Lemma 15.17): at every resolution of the regular frame,
readers acting by the legs of an actual chart whose readers of the fused letters are right linear at every charged
datum over the frame and are cut by head cuts into pieces with the dimension counts of the block dimension of the
cell. -/
abbrev RNatCell.CellReadersActP (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) :=
  ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k),
    Σ' J : RNatCell.LegsCompReaders cell Dt L R',
      J.toOpenedCompReaders.PairRight ∧ FusedHeadPieceCounts cell cell.countScale J.toOpenedCompReaders

/-- **The comparison codes of codes at the sorts are the comparison code of the cell** (Lemma 15.17): at some
end-cut map of the host letter and laws of the comparison code on the cut range `J = (D ⊗ D) J′`, the codes at the two
comparison sorts are the code of the comparison code on the cut range. -/
def RNatCell.JCodesAt (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) : Prop :=
  ∃ (Dm : _ ⟶ _) (n : ℕ) (h : cell.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = cell.jScale n),
    ∀ j, (Lc (RNatSort.comp j)).code = (cell.jCutWordCode Dm n h hs).codeR

/-- **The comparison codes of codes at the sorts are pin-summed sub-codes of the comparison code of the cell**
(Lemma 15.17): at some end-cut map of the host letter, laws of the comparison code on the cut range
`J = (D ⊗ D) J′` with the scale of its product in the field and the end cut natural for the wires, the code at each
comparison sort is a sub-code of the code on the cut range on an isometry into its range. -/
def RNatCell.JCutCodesAtD (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) : Prop :=
  ∃ (Dm : _ ⟶ _) (n : ℕ) (h : cell.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = cell.jScale n)
    (hE : cell.JCutWireNat Dm), ∀ j, ∃ (k : ℕ)
      (Dd : RNatCell.CellDiagData cell (cell.jCutWordCode Dm n h hs) (cell.jCutLetterPasses Dm n h hE) k),
      (Lc (RNatSort.comp j)).code = RNatCell.cellDiagCode Dd

/-- **The new codes of the verification component at the cell** (Lemma 15.17): the
sorts of the new codes are those of `RNatSort`; at every resolution of the regular frame of the extended family the
copied-point pattern at every pair of places is central (Section 15 with Lemma 15.17: every position acts equally on
both sides of every transported lift of the new codes, so the copied point of each old sort flips through every new
code); and the placement is that of the cell's own codes, given at their left letters (`cellPlacement` of `cellCodes`:
the grade code, the code of the centre and the two comparison codes of a choice of the laws of the comparison code on
the cut range, `RNatCell.OwnCodesJ`), with readers of the comparison codes at the places of every frame whose places
have the block dimension of the cell (`RNatCell.CellReadersActP`). -/
structure RNatCodes (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) : Prop where
  sorts : Nonempty (N.τ ≃ RNatSort)
  central : ∀ (Cd : N.family.Coords) {k : ℕ} (R : Cd.FrameResolution k)
    (l : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r : Fin (Fintype.card (Cd.X (Sum.inl true)))),
    leftMulM R.toSlotFrame.mul (N.copiedPointPattern R l r) = rightMulM R.toSlotFrame.mul (N.copiedPointPattern R l r)
  own : ∃ (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (_ : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (_ : N = openedNewCodes (cellCodes cell Lc) L)
    (_ : cell.OwnCodesJ Lc), HEq Np (cellPlacement cell (cellCodes cell Lc) L)
  /-- The codes at the comparison sorts are pin-summed sub-codes of the comparison code of the cell on the cut range
  at some of its laws. -/
  jcodes : ∃ (Dm : _ ⟶ _) (n : ℕ) (h : cell.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = cell.jScale n)
    (hE : cell.JCutWireNat Dm), ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → ∃ (k : ℕ)
      (Dd : RNatCell.CellDiagData cell (cell.jCutWordCode Dm n h hs) (cell.jCutLetterPasses Dm n h hE) k),
      N.G.code t = RNatCell.cellDiagCode Dd

/-- **The adjoint of the action of the comparison codes is actual at the placement of the cell** (Lemma 15.17: the
reader and its adjoint are actual): the placement of the cell's codes has the charts of the opened words. -/
theorem RNatCell.cellPlacement_jActualAdj (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} {R' : Cd.FrameResolution k} (J : OpenedCompReaders Dt L R') :
    (cellPlacement cell Dt L).JActualAdj J :=
  fun j => J.actualAdj j

/-- **The readers of the fused letters are the refined readers of the comparison codes** at a family of codes equal
to the family of the codes realized in opened words Lemmas 15.17, 15.16 and 13.19: at the
extended readers `E₀` of the action of the readers `J` at the resolution, head cuts of the pair words with the legs of
their places read on their legs, the head cuts and legs of the frame at the cell, whose pieces have the dimension
counts of the block dimension of the cell, refined at the copied points by the turned action of the centre
(`RNatCell.CentreCutsTurned`) with place cuts commuting with the readers (`RNatCell.CentreCutsTurnedComm`), and the
readers are the refined extended readers of the head cuts. -/
def RNatCell.ReadersAtOpened (cell : RNatCell S C finite) {N : FrobNewCodes S} {Dt : RNatSort → OpenedCode S}
    {L : CrossLaws Dt} (e : N = openedNewCodes Dt L) (J : RNatCell.CellReadersActP cell Dt L) {Cd : N.family.Coords}
    {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) : Prop := by
  subst e
  exact ∃ hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range,
    ∃ (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts) (HL : H.Legs)
      (LR : H.LegReads HL),
      cell.HeadsAtOpened rfl R' X (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL
          LR ∧
        ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
          (cell.countScale : (X.fusedInputsSys
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).srt
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).rs
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).readerL
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).readerLaws).L.K) ∧
        cell.CentreCutsTurned L H ∧ cell.CentreCutsTurnedComm L H ∧
        E = H.refinedExtended HL LR

/-- At the family of the codes realized in opened words, the readers of the fused letters are the refined readers of
the comparison codes when they are the refined extended readers of head cuts of the extended readers of the action of
`J`, read on their legs, with the head cuts and legs of the frame at the cell and the counts of their pieces. -/
theorem RNatCell.readersAtOpened_rfl (cell : RNatCell S C finite) {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    (J : RNatCell.CellReadersActP cell Dt L) {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (E : X.ExtendedReaders) :
    cell.ReadersAtOpened rfl J R' X E ↔
      ∃ hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
          X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
            X.L.complexEmbedding.range,
        ∃ (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts) (HL : H.Legs)
          (LR : H.LegReads HL),
          cell.HeadsAtOpened rfl R' X (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H
              HL LR ∧
            ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
              (cell.countScale : (X.fusedInputsSys
                (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).srt
                (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).rs
                (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).readerL
                (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).readerLaws).L.K) ∧
            cell.CentreCutsTurned L H ∧ cell.CentreCutsTurnedComm L H ∧
            E = H.refinedExtended HL LR :=
  Iff.rfl

set_option maxHeartbeats 330000 in
/-- **The readers of the fused letters are those of the comparison codes of the cell's own codes**
(for Lemma 15.23): the new codes are the cell's own codes given at their left letters, with readers `J` of
the comparison codes at the places of every frame, the extended readers are those of the action of `J` at the
resolution, and the entries of the sub-codes of the comparison codes, of their isometries and of the slot embeddings
lie in the record field for codes of the cell giving these left letters. -/
def RNatCell.OwnReadersAt (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords}
    {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) : Prop :=
  ∃ (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (e : N = openedNewCodes (cellCodes cell Lc) L)
    (_ : cell.OwnCodesJ Lc), HEq Np (cellPlacement cell (cellCodes cell Lc) L) ∧ cell.ReadersAtOpened e J R' X E ∧
      ∃ (hper' : 2 < period) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
        (Hz' : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
        (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
        (∀ j, cell.SortBridged (comp j) hper') ∧ Lc = cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd ∧
        ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ X.L.complexEmbedding.range

/-- **The record frame at the cell** (Theorem 15.1 with the position chosen first,
Lemmas 15.17, 13.19, 13.25, 13.27 and 17.24): the coordinates of the resolution algebraic and in the
record field with those of the cell's opening and the
entries of the extended family; the support record of the pair and the root read as `1`; the readers of the fused
letters actual on the lines of the merged frame and those of the action of the comparison codes `J` of the cell's own
codes; the root a minimal nonzero available projection for the actual elements of the extended family placed by
ranges, below the copied-point pattern at the places `l₀'`, `r₀'`; and the facts of the fused frame: the code legs and
the physical frame with its closure, top wiring and finitely many rays of readings, the scalar at the root, the
standard bends, the atoms and the central idempotents, the square roots `√n`, `n ≤ q`, and the entries of the code of
the centre and of the slot embeddings in the record field; the coordinates rank the points of the comparison codes
positively, so that those of the bundle codes are numbered first. -/
structure RNatFrameFacts (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q') : Prop where
  coords : ∀ t i, IsAlgebraic ℚ (R'.ι t i)
  resolution : ∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range
  opening : ∀ x i, cell.O.res.ι x i ∈ X.L.complexEmbedding.range
  family : N.family.OverL X.L
  support : X.SupportRecord pair
  root : X.L.complexEmbedding X.root = 1
  readers : ∃ rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t),
    (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd
  ownReaders : cell.OwnReadersAt Np R' X E
  available : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h
  position : X.complexData.prod X.h (N.copiedPointPattern R' l₀' r₀') = X.h
  pos : 0 < q'
  closure : PhysicalClosure PF (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws CL
  top : TopWiring PF
  rays : ∀ (s t : Shape (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letters) (a : PF.Attach s)
    (b : PF.Attach t),
    (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite
  rootScalar : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.RootScalarAt
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
  bends : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.StandardBends
  atoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a
  centralIdems : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.CentralIdemsFromField
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
  sqrts : ∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n
  centre : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range
  ranked : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0

/-- **The column map of the chain of the old reference into the regular frame is over the record field** at every
record frame of the cell (Lemma 15.23): the extended family, the resolution of the frame and the opening of
the cell are. -/
theorem RNatFrameFacts.chain_overL {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement}
    {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
    {l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))} {r₀' : Fin (Fintype.card (Cd.X (Sum.inl true)))}
    {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
    {E : X.ExtendedReaders} {q' : ℕ}
    {CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q'}
    {PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'}
    (hF : RNatFrameFacts cell Np R' l₀' r₀' X E CL PF) :
    MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K :=
  FrameChain.frameChainOf_K_overL_of_family S.outer N.G N.mixed Cd cell.O X.conj X.hconj R' hF.family hF.resolution
    hF.opening

end Cell

/-! ## The inputs and the frontier input -/

/-- **The new codes of the verification component placed at every support pair** (Lemma 15.17): at every support pair of
every two-power cyclic presentation of entry period at least four with finite raw type and conjugation roots, and
every charged support datum there, a cell and new codes of Section 13 with a placement on the local palette that are
the codes of the verification component at the cell. -/
def RNatPlacement : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair),
        ∃ (cell : RNatCell S C finite) (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np

/-- **The parts of the complete entries at every record frame of the codes of the verification component**
(Section 15): at entry period at least four, at every support pair, every cell and every placement of
the codes of the verification component at the cell, at every record frame rooted below the cell's position, for every
top label, phase data of the fused inputs with correct, valid and gated trees and the physical phase
program of Lemma 15.24 of the label. -/
def RNatEntry : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
        ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
            (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
          (E : X.ExtendedReaders) {q' : ℕ}
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
          RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
              (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF →
            EntryLabelParts (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)

/-- **The cap tests on the record legs at every record frame of the codes of the verification component**
(for Lemma 15.23): at entry period at least four, at every support pair, every cell and every placement of
the codes of the verification component at the cell, at every record frame rooted below the cell's position, programs
deciding the cap test and the kernel test of the compilation of the fused datum on its code legs. -/
def RNatCapTests : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
        ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
            (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
          (E : X.ExtendedReaders) {q' : ℕ}
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
          RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
              (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF →
            CapTestPhysPrograms (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)
              (X.rnatCompilationSys E.srt E.rs E.readerL E.readerLaws) CL

/-! ## The inputs of the odd record evaluation -/

/-- **The codes of the verification component at every cell** (Lemma 15.17): at
every support pair of every two-power cyclic presentation of entry period at least four with finite raw type and
conjugation roots, every charged support datum and every cell there, new codes of Section 13 with a placement on the
local palette that are the codes of the verification component at the cell. -/
def RNatCodesAtCells : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np

/-- **The codes at every cell place the codes at every support pair**: the cell exists (`exists_rnatCell`). -/
theorem rnatPlacement_of_codesAtCells (h : RNatCodesAtCells) : RNatPlacement := by
  intro q P Rp D s C hs finite roots pair _ _ S
  obtain ⟨cell⟩ := exists_rnatCell S C finite roots
  obtain ⟨N, Np, hN⟩ := h C hs finite roots pair S cell
  exact ⟨cell, N, Np, hN⟩

/-- **The inputs of the odd record evaluation at the support pairs** (Section 15): the codes of the
verification component at every cell, the parts of the complete entries and the programs of the cap tests at every
record frame of these codes. -/
structure CompiledChoiceOpenInputs : Prop where
  codes : RNatCodesAtCells
  entry : RNatEntry
  capTests : RNatCapTests

end SymPlGH.Evaluation.Odd.Record
