module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRightPinLawSum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceSummedLaw
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersSlotsMates
public import SymPlGH.Evaluation.Odd.Fine.PinCableCollapse
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeLactPinsAt
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLeftSameLaw

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinOrth
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The per-piece data of the left reader laws at the cell's own codes from the charts of the pieces at the code columns
(Lemma 15.17)

See Lemmas 15.17 and 13.19.

At the cell's own codes, for every corner and live piece, the fields of `RNatCell.BentCellPremises.FactorPiecesLeft`
are filled with the pins `T = X_false × X_true` of the copied point pair (`e` the identity): the whole turned left
action on pins is `rnatBentWholeLactPins`, the blocks `K_(p q)` are those of the cell pin passage of the host word
renumbered on its record word, and the slices at the columns `y` of the code are
`G_(p y) = ∑_k (∑_w a_(k w) F_p Mid_(p w)) R_(k y)`: the head cut of the passed partition of the points of J,
`F_p Θ_y = ∑_l (F_p Q_l) (S_(l y) ⊗ 1)`, read with weights `a` independent of the pin and the passage factors `R` on the
right. When the pinned readings of the host commute with the factors `R` (the passage of the comparison code through
the head letter is natural for the host action), the same-pin law is `RNatCell.record_sameLaw_left` combined over the
columns (`Fine.sameLaw_columns_right`; `rnatBentFactorPiecesLeft_of_columns`). What remains per piece is the chart of
the piece on these slices, the naturality of the host for the factors `R`, the moves of the factors through the host
word and the selection of the factors by the pins (`RNatBentPieceChartsLeftCol`), with the identifications of the pair
word and of the host word with record words of the cell and the leg data of J.

When the host word moves the columns as well, the factors moving by `K_(p q) M_(i j)` (the pin by the cell pin
passage, the column by the moves `M` of the comparison code), the naturality of the pinned readings for the passage of
the factors `R` through the host, `P_q (∑_j M_(i j) ⊗ R_(k j)) = R_(k i) P_q`, gives the transported same-pin law
(`Fine.sameLaw_columns_right_moves`; `RNatBentPieceChartsLeftColMoves`, `rnatBentFactorPiecesLeftMoves_of_columns`).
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
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.OrderedCoordinateMatrix
open RNatCell (cellAppendEquiv cellPairPassMat cellWv cellW pairReadAll)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC
  Notation.KWC Notation.hFC Notation.PremC Notation.hPC_tyKJ Notation.EJ Notation.IbJ_WbJ_etc Notation.vWJ
  Notation.wTJ_wFJ_etc Notation.EDagY_YB_etc Notation.RngY_WAY_etc SymPlGH.Evaluation.Odd.Record.Notation.ExtCY
  Notation.CBaseY_EActY RNatCell.Notation.cw SymPlGH.Evaluation.Odd.Record.Notation.PosEY

set_option hygiene false in
local notation "evC" => (Equiv.cast (congrArg (WordIdx (RnC).letterDim) hv)).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))

set_option hygiene false in
local notation "ehC" => (Equiv.cast (congrArg (WordIdx (RnC).letterDim) hh)).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ))

open scoped Notation.PckJ Notation.FsJ_mulRJ_etc

set_option hygiene false in
local notation "PsJ" s:max => (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
    RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC))) (s, z) (s, y)).submatrix
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hv))
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hu)))

set_option hygiene false in
local notation "GcJ" p:max y:max =>
  (∑ k, (show Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ from
    ∑ w, wt k w • (LfB (RNatCell.cellPairPt S) p * MidS p w).submatrix (evC) (evC)) * Rt k y)

open Lean Elab Tactic Meta in
/-- `inline_goal`: the goal with its definitions `BentCellPremises.FactorPiecesLeft…` unfolded and their auxiliary
proofs written in place; the kernel checks the agreement. -/
local elab "inline_goal" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty ← deltaExpand ty (fun n => n.getPrefix == `SymPlGH.Evaluation.Odd.Record.RNatCell.BentCellPremises &&
      (n.getString!).startsWith "FactorPiecesLeft")
    let ty := SymPlGH.inlineAuxProofs (← getEnv) SymPlGH.isAuxProofName ty.headBeta
    replaceMainGoal [← g.replaceTargetDefEq ty]

set_option maxHeartbeats 4000000 in
/-- **The charts of the pieces at the cell's own codes on the slices at the code columns**
(Lemma 15.17): at every corner and live piece, identifications of the pair word, of the host word and of their
juxtaposition with record words of the cell, leg data of J (`X₁`, `X₂`, `r`, `l` with the commutation of the moved host
action with `r`, the realization of `l` fixed by the position and the support form of `r`), and factors indexed by the
pins of the copied point pair and columns `y`, such that the chart of the piece is `∑_(p,y) A_(p,y) ⊗ G_(p y)` with
`G_(p y) = ∑_k (∑_w a_(k w) F_p Mid_(p w)) R_(k y)` with the pinned readings of the host commuting with the factors `R`,
the factors move through the host word by the blocks of the cell pin passage
keeping `y`, and the twisted pins select the factors at their pins. -/
prop_def RNatBentPieceChartsLeftCol : Prop :=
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
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
    ∃ (hv : vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
      (hu : (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))
      (hh : (PremC).Cw.vacua.host (tyKJ).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ))
      (X₁ X₂ : Detectors.Alpha.AWords (LObjY)) (_ : RNatCell.cellWireWords cell X₁) (_ : RNatCell.cellWireWords cell X₂)
      (r : RNatCell.cellWv cell ⊗ X₁ ⟶ RNatCell.cellWv cell) (l : X₂ ⊗ RNatCell.cellW cell ⟶ RNatCell.cellW cell)
      (_ : r.hom ∈ (EActY).actual) (_ : l.hom ∈ (EActY).actual)
      (_ : ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell).hom ∈ (EActY).actual)
      (_ : Chains.LeftRightComm
        (RNatCell.cellUnitorActL cell ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell)) r)
      (_ : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
      (Xm : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
      (_ : ∀ t x, RNatCell.cellMidR cell r (t, x) = RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
        (RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
          (Xm x * RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t)))
      (J' Kk : Type) (_ : Fintype J') (_ : DecidableEq J') (_ : Fintype Kk)
      (wt : Kk → Fine.wordTy (YB) ((CBaseY) (X₁ ⊗ X₂)) → ℂ)
      (Rt : Kk → J' → Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (A : oneSlotPt S × J' → Matrix (RbJ).Reg (RbJ).Reg ℂ),
      wordMatChart (lawsbJ) (PckJ a) = ∑ x, A x ⊗ₖ GcJ x.1 x.2 ∧
      (∀ q' k y, PsJ q' * ((1 : Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
          (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) ⊗ₖ Rt k y).submatrix
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) = Rt k y * PsJ q') ∧
      (∀ x, rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) (A x) =
        ∑ z, A z ⊗ₖ (if z.2 = x.2 then
          (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) x.1 z.1).submatrix (ehC) (ehC) else 0)) ∧
      (∀ s x, mulRJ (FsJ s) (A x) = if s = x.1 then A x else 0) ∧
      (∀ s x, mulRJ (A x) (FsJ s) = if s = x.1 then A x else 0)) (BIX)

set_option maxHeartbeats 4000000 in
/-- **The charts of the pieces at the cell's own codes on the slices at the code columns, with the columns moved by
the host** (Lemma 15.17): at every corner and live piece, identifications of the pair word, of the
host word and of their juxtaposition with record words of the cell, leg data of J (`X₁`, `X₂`, `r`, `l` with the
commutation of the moved host action with `r`, the realization of `l` fixed by the position and the support form of
`r`), and factors indexed by the pins of the copied point pair and columns `y`, such that the chart of the piece is
`∑_(p,y) A_(p,y) ⊗ G_(p y)` with `G_(p y) = ∑_k (∑_w a_(k w) F_p Mid_(p w)) R_(k y)`, the factors move through the host
word by the blocks of the cell pin passage on the pin and by moves `M` of the comparison code on the column, the
pinned readings are natural for the passage of `R` through the host, `P_q (∑_j M_(i j) ⊗ R_(k j)) = R_(k i) P_q`, and
the twisted pins select the factors at their pins. -/
prop_def RNatBentPieceChartsLeftColMoves : Prop :=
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
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
    ∃ (hv : vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
      (hu : (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))
      (hh : (PremC).Cw.vacua.host (tyKJ).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ))
      (X₁ X₂ : Detectors.Alpha.AWords (LObjY)) (_ : RNatCell.cellWireWords cell X₁) (_ : RNatCell.cellWireWords cell X₂)
      (r : RNatCell.cellWv cell ⊗ X₁ ⟶ RNatCell.cellWv cell) (l : X₂ ⊗ RNatCell.cellW cell ⟶ RNatCell.cellW cell)
      (_ : r.hom ∈ (EActY).actual) (_ : l.hom ∈ (EActY).actual)
      (_ : ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell).hom ∈ (EActY).actual)
      (_ : Chains.LeftRightComm
        (RNatCell.cellUnitorActL cell ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell)) r)
      (_ : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
      (Xm : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
      (_ : ∀ t x, RNatCell.cellMidR cell r (t, x) = RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
        (RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
          (Xm x * RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t)))
      (J' Kk : Type) (_ : Fintype J') (_ : DecidableEq J') (_ : Fintype Kk)
      (wt : Kk → Fine.wordTy (YB) ((CBaseY) (X₁ ⊗ X₂)) → ℂ)
      (Rt : Kk → J' → Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (Mt : J' → J' → Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
        (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
      (A : oneSlotPt S × J' → Matrix (RbJ).Reg (RbJ).Reg ℂ),
      wordMatChart (lawsbJ) (PckJ a) = ∑ x, A x ⊗ₖ GcJ x.1 x.2 ∧
      (∀ q' k i, PsJ q' * (∑ j, Mt i j ⊗ₖ Rt k j).submatrix
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) = Rt k i * PsJ q') ∧
      (∀ x, rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) (A x) =
        ∑ z, A z ⊗ₖ (mulHJ ((passageBlock (RNatCell.cellPairPassMat cell (HBJ)) x.1 z.1).submatrix (ehC) (ehC))
          (Mt z.2 x.2))) ∧
      (∀ s x, mulRJ (FsJ s) (A x) = if s = x.1 then A x else 0) ∧
      (∀ s x, mulRJ (A x) (FsJ s) = if s = x.1 then A x else 0)) (BIX)

set_option maxHeartbeats 4000000 in
/-- **The charts of the slot pieces at the cell's own codes on the slices at the code columns**
(Lemma 15.17): at every corner and live slot piece, identifications of the pair word, of the host word and of
their juxtaposition with record words of the cell, leg data of J (`X₁`, `X₂`, `r`, `l` with the commutation of the
moved host action with `r`, the realization of `l` fixed by the position and the support form of `r`), and factors
    indexed by the
pins of the copied point pair and columns `y`, such that the chart of the piece is `∑_(p,y) A_(p,y) ⊗ G_(p y)` with
`G_(p y) = ∑_k (∑_w a_(k w) F_p Mid_(p w)) R_(k y)` with the pinned readings of the host commuting with the factors `R`,
the factors move through the host word by the blocks of the cell pin passage
keeping `y`, and the twisted pins select the factors at their pins. -/
prop_def RNatBentPieceChartsLeftColSlots : Prop :=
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
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
    (∃ s : (IbJ).datum.SlotPiece, (IbJ).datum.slotMateEquiv.symm a = Sum.inl s) →
    ∃ (hv : vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
      (hu : (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))
      (hh : (PremC).Cw.vacua.host (tyKJ).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ))
      (X₁ X₂ : Detectors.Alpha.AWords (LObjY)) (_ : RNatCell.cellWireWords cell X₁) (_ : RNatCell.cellWireWords cell X₂)
      (r : RNatCell.cellWv cell ⊗ X₁ ⟶ RNatCell.cellWv cell) (l : X₂ ⊗ RNatCell.cellW cell ⟶ RNatCell.cellW cell)
      (_ : r.hom ∈ (EActY).actual) (_ : l.hom ∈ (EActY).actual)
      (_ : ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell).hom ∈ (EActY).actual)
      (_ : Chains.LeftRightComm
        (RNatCell.cellUnitorActL cell ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell)) r)
      (_ : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
      (Xm : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
      (_ : ∀ t x, RNatCell.cellMidR cell r (t, x) = RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
        (RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
          (Xm x * RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t)))
      (J' Kk : Type) (_ : Fintype J') (_ : DecidableEq J') (_ : Fintype Kk)
      (wt : Kk → Fine.wordTy (YB) ((CBaseY) (X₁ ⊗ X₂)) → ℂ)
      (Rt : Kk → J' → Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (A : oneSlotPt S × J' → Matrix (RbJ).Reg (RbJ).Reg ℂ),
      wordMatChart (lawsbJ) (PckJ a) = ∑ x, A x ⊗ₖ GcJ x.1 x.2 ∧
      (∀ q' k y, PsJ q' * ((1 : Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
          (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) ⊗ₖ Rt k y).submatrix
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) = Rt k y * PsJ q') ∧
      (∀ x, rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) (A x) =
        ∑ z, A z ⊗ₖ (if z.2 = x.2 then
          (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) x.1 z.1).submatrix (ehC) (ehC) else 0)) ∧
      (∀ s x, mulRJ (FsJ s) (A x) = if s = x.1 then A x else 0) ∧
      (∀ s x, mulRJ (A x) (FsJ s) = if s = x.1 then A x else 0)) (BIX)

set_option maxHeartbeats 4000000 in
/-- **The charts of the slot pieces at the cell's own codes on the slices at the code columns, with a summed centre
cut** (Lemmas 15.16 and 15.17): as `RNatBentPieceChartsLeftColSlots`, with the factors indexed also
by a point `c` of the centre, the slices `G_(p y) S(p, c)` with centre slices read at the pin of the factor, the
factors moving the centre point by `B_Z` through the host word, the moved centre cut passing literally at every pin,
`Σ_c B_Z(c', c) ⊗ S(p, c) = 1 ⊗ S(p, c')`, and the pinned readings carrying the centre slices along the blocks of the
cell pin passage, `P_q (Σ_p K(p, q) ⊗ S(p, c)) = S(q, c) P_q`. -/
prop_def RNatBentPieceChartsLeftColSlotsZ : Prop :=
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
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
    (∃ s : (IbJ).datum.SlotPiece, (IbJ).datum.slotMateEquiv.symm a = Sum.inl s) →
    ∃ (hv : vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
      (hu : (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))
      (hh : (PremC).Cw.vacua.host (tyKJ).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ))
      (X₁ X₂ : Detectors.Alpha.AWords (LObjY)) (_ : RNatCell.cellWireWords cell X₁) (_ : RNatCell.cellWireWords cell X₂)
      (r : RNatCell.cellWv cell ⊗ X₁ ⟶ RNatCell.cellWv cell) (l : X₂ ⊗ RNatCell.cellW cell ⟶ RNatCell.cellW cell)
      (_ : r.hom ∈ (EActY).actual) (_ : l.hom ∈ (EActY).actual)
      (_ : ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell).hom ∈ (EActY).actual)
      (_ : Chains.LeftRightComm
        (RNatCell.cellUnitorActL cell ((RNatCell.CellWordCode.eOf (KWC) ▷ wTJ) ≫ RNatCell.cellSideRU cell)) r)
      (_ : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
      (Xm : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
      (_ : ∀ t x, RNatCell.cellMidR cell r (t, x) = RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
        (RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t *
          (Xm x * RNatCell.cellWvPinBlock cell (RNatCell.cellPairPt S) t)))
      (J' Z Kk : Type) (_ : Fintype J') (_ : DecidableEq J') (_ : Fintype Z) (_ : DecidableEq Z) (_ : Fintype Kk)
      (wt : Kk → Fine.wordTy (YB) ((CBaseY) (X₁ ⊗ X₂)) → ℂ)
      (Rt : Kk → J' → Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (Sz : oneSlotPt S → Z → Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (BZ : Z → Z → Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
        (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
      (A : oneSlotPt S × (J' × Z) → Matrix (RbJ).Reg (RbJ).Reg ℂ),
      wordMatChart (lawsbJ) (PckJ a) = ∑ x, A x ⊗ₖ (GcJ x.1 x.2.1 * Sz x.1 x.2.2) ∧
      (∀ q' k y, PsJ q' * ((1 : Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
          (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) ⊗ₖ Rt k y).submatrix
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) = Rt k y * PsJ q') ∧
      (∀ (p : oneSlotPt S) c', ∑ c, BZ c' c ⊗ₖ Sz p c =
        (1 : Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
          (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) ⊗ₖ Sz p c') ∧
      (∀ (q' : oneSlotPt S) c, PsJ q' * (∑ p : oneSlotPt S,
          (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) p q').submatrix (ehC) (ehC) ⊗ₖ Sz p c).submatrix
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) = Sz q' c * PsJ q') ∧
      (∀ x, rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) (A x) =
        ∑ z, A z ⊗ₖ mulHJ (if z.2.1 = x.2.1 then
          (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) x.1 z.1).submatrix (ehC) (ehC) else 0)
            (BZ z.2.2 x.2.2)) ∧
      (∀ s x, mulRJ (FsJ s) (A x) = if s = x.1 then A x else 0) ∧
      (∀ s x, mulRJ (A x) (FsJ s) = if s = x.1 then A x else 0)) (BIX)

end SymPlGH.Evaluation.Odd.Record
