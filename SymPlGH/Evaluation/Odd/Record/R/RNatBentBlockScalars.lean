module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSurvivingBlockScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.CellImgInField
public import SymPlGH.Evaluation.Odd.Record.CompPlaceUnitNonzero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# One surviving block per atom at the cell's own codes from scalar readings of the blocks (Lemma 15.17)

Lemmas 15.16 and 15.17.

`RNatBentBlockScalars`: in the setting of `RNatBentSurvivingBlocks`, at the vacuum `CellBentData.vsel` of each slot and
atom of the scalars
passing the embedded letters, and at every such atom and live slot piece the left and right turned actions of the
blocks reading as scalars forming a partition of `1`
(`RNatCell.CellBentData.BlockScalars`). It gives `RNatBentSurvivingBlocks`
(`rnatBentSurvivingBlocks_of_blockScalars`); the images lie in the field and every letter has readers at the opened
readers (`RNatCell.imgInField_extendedReadersOfOpened`,
`ResolvedChargedData.extendedReadersOfOpened_readerCount_pos`).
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

open Lean Meta Elab Term in
/-- `bapp% f B a₁ … aₙ`: `f` applied to its first explicit argument `B` and the further explicit arguments `aᵢ`, each
elaborated alone; the implicit arguments of `f` are read off the type of `B`, and the kernel checks the application. -/
local elab "bapp% " f:term:max B:term:max xs:(ppSpace colGt term:max)* : term => do
  let alone (a : Syntax) : TermElabM Lean.Expr := do
    let e ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt a "bapp%: this argument has unassigned metavariables"
    return e
  let fe ← alone f
  let be ← alone B
  let (ms, bis, _) ← forallMetaTelescope (← inferType fe)
  let some k := bis.findIdx? (· == BinderInfo.default) | throwError "bapp%: no explicit argument"
  unless ← isDefEq (← inferType ms[k]!) (← inferType be) do
    throwErrorAt B "bapp%: the type of this argument does not fit"
  ms[k]!.mvarId!.assign be
  let mut i := k + 1
  for x in xs do
    if h : i < ms.size then
      ms[i].mvarId!.assign (← alone x)
      i := i + 1
    else throwErrorAt x "bapp%: too many arguments"
  let e ← instantiateMVars (mkAppN fe (ms.extract 0 i))
  if e.hasExprMVar then throwError "bapp%: some arguments are not given"
  return e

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

open scoped SymPlGH.Evaluation.Odd.Record.Notation.Ib

variable {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K} {hO : MatOverL X.L Y.O.res.ι}

/-- **The blocks of the host read as scalars forming a partition of `1` at every atom, at the vacua of the host, with
a sort and a slot of each piece** (Lemma 15.17), for inputs `B` of the host of the cell. -/
def CellBentInputs.BlockScalarsAt (B : CellBentInputs Y Np R' X E hK hO) : Prop :=
  ∃ (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    B.data.BlockScalars (fun c => ((RecordDatum.WireCell.lifts B.data.cw).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws B.data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c)
      (fun c₀ a => B.data.vsel c₀ ((Ib).datum.slotOfPiece a)) B.data.turnedTL B.data.turnedTR

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC


set_option linter.unusedVariables false in
set_option maxHeartbeats 6400000 in
/-- **The blocks read as scalars forming a partition of `1` at every atom of the scalars passing the embedded
letters, at the cell's own codes** (Lemma 15.17): in the setting of `RNatBentFrameRest`. -/
def RNatBentBlockScalars : Prop :=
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
  RNatCell.CellBentInputs.BlockScalarsAt (BIX)

end SymPlGH.Evaluation.Odd.Record
