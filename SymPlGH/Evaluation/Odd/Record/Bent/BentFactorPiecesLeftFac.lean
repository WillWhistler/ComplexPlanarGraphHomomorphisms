module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFactorPiecesLeftCol
public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePlaceCutSandwich
public import SymPlGH.Evaluation.Odd.Fine.PieceRowFactors
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRowSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPins
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairHostWords
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMatePairingSelf
public import SymPlGH.Evaluation.Odd.Fine.CentrePinSpan
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidJ
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The charts of the pieces at the code columns from their factors at the position place pair
(Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

At the cell's own codes, let the factors of a live piece be the sandwiches by the old place pins at the place pair
of the position of the cut images of the points of the comparison code, combined along the row coefficients of the
head cut of the passed slices, times the image of the point `x` of the centre leg of the refined piece:
`A'_(t, (ℓ, x)) = (Σ_h T_t(ℓ, h) R(1 y_L) R(1 y_R) R(c₀ y_J h) · R(1 y_L) R(1 y_R)) R(1 y_Z x)`. The chart
of the piece read through `D Θ D` (`RecordDatum.wordMatChart_piece_placeCut_sandwich`) and the row form of the head
cut, `F_t Θ_h = Σ_ℓ T_t(ℓ, h) F_t Q_ℓ` (`RNatCell.headCut_mul_pointTheta_row`), puts the chart on these factors and the
slices `F_t Q_ℓ` at the middle coordinates, with factors of the passage scalar on the word of the slices, so the
naturality of the host for them holds (`Fine.mul_kron_one_smul_one`). The twisted pins are products of the place
images of the points of the last two slots, orthogonal commuting idempotents (`RNatCell.cellTwistedPins_placeFactors`),
so they select the combined factors at their pin (`Fine.pins_select_sandwichFactors`, `Fine.pins_select_rowComb`).
When the row coefficients
intertwine the moves of the images of the comparison code through one wire pair with the products of the moves of the
two old images, the combined factors cross the host word keeping `ℓ` and moved by the blocks of the cell pin passage
(`RNatCell.rightCutMat_cellHost_rowComb_keep`); the image of the centre point moves by the host moves of the centre,
and the summed centre cut passes literally. This gives
`RNatBentPieceChartsLeftColSlotsZ` (`rnatBentPieceChartsLeftColZ_of_factors`).
-/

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
  Notation.wTJ_wFJ_etc Notation.hvJ_evC_etc Notation.hhJ_huJ Notation.gJ Notation.aYJ_bYJ_etc Notation.EDagY_YB_etc
  Notation.RngY_WAY_etc SymPlGH.Evaluation.Odd.Record.Notation.ExtCY Notation.CBaseY_EActY RNatCell.Notation.cw
  SymPlGH.Evaluation.Odd.Record.Notation.PosEY Notation.PckJ Notation.FsJ_mulRJ_etc Notation.AFJ Notation.HW8J
  Notation.CP8J_PinJ

set_option hygiene false in
local notation "AJz" x:max => ((∑ h, Tr x.1 x.2.1 h •
  (AFJ ((x.1, h) : oneSlotPt S × ((NC).family.code sJ).H) * PinJ x.1)) * ZJ x.2.2)

open scoped Notation.hhwJ Notation.BZJ

set_option hygiene false in
local notation "AJr" x:max => (∑ h, Tr x.1 x.2 h • (AFJ ((x.1, h) : oneSlotPt S × ((NC).family.code sJ).H) * PinJ x.1))

open Lean Meta Elab Term in
/-- `bodies_at% F G`: for Prop definitions `F` and `G` with the same binders, each ending in an application of a
function of the inputs `B` to the inputs of the host, the proposition `∀ binders B, F-body B → G-body B`. -/
local elab "bodies_at% " f:ident g:ident : term => do
  let some vf := (← getEnv).find? (← realizeGlobalConstNoOverload f) |>.bind (·.value?)
    | throwError "bodies_at%: no value"
  let some vg := (← getEnv).find? (← realizeGlobalConstNoOverload g) |>.bind (·.value?)
    | throwError "bodies_at%: no value"
  forallTelescope vf fun xs bf => do
    let bg ← instantiateForall vg xs
    let some lf := (if bf.isApp && bf.appFn!.isLambda then some bf.appFn! else none)
      | throwError "bodies_at%: first body not an application of a function of the inputs"
    let some lg := (if bg.isApp && bg.appFn!.isLambda then some bg.appFn! else none)
      | throwError "bodies_at%: second body not an application of a function of the inputs"
    unless lf.bindingDomain! == lg.bindingDomain! do throwError "bodies_at%: different inputs"
    withLocalDeclD `B lf.bindingDomain! fun b => do
      mkForallFVars (xs.push b) (← mkArrow (lf.bindingBody!.instantiate1 b) (lg.bindingBody!.instantiate1 b))


set_option maxHeartbeats 4500000 in
/-- **The charts of the pieces at the code columns on the sandwiched factors combined along the row coefficients**
(Lemmas 15.16 and 15.17): as `RNatBentPieceChartsLeftColSlotsZ`, with the
factors the cut images of the
points of the comparison code sandwiched by the old place pins at the place pair of the position and combined along row
coefficients `T`, the images lifted to the record field, the factors of the passage scalar on the word of the slices,
the row coefficients intertwining the moves of the images of the comparison code through one wire pair with the
products of the moves of the two old images, the host word four wire pairs on the charged letters (so that the
combined factors cross it keeping the middle coordinate and carrying the pin by the blocks of the cell pin passage),
and the right multiplications by the old images at the position the place images of the points of the last two
slots moved by the slot twist, along equivalences of the points matching the pin points; the twisted pins then select
the combined factors (`RNatCell.cellTwistedPins_placeFactors`). The word identifications, the host word, its kept
letters and the centrality of the atom are those of the cell (`RNatCell.cellWord_pairWires`, `cellWord_hostBlocks`).
The image `R(1 y_Z x)` of the point of the centre leg moves through the host word by the host moves of the centre
(`rightCutMat_host_image`) and lies in the span of factors each under a single pair of old place pins, so commutes
with the old images (`Fine.comm_of_pinSpan_all`), and the slices carry the centre slices `S(p, x)`, read at the pin
`p` of the factor. The moved centre cut passes the host word literally at every pin,
`Σ_x B_Z(x', x) ⊗ S(p, x) = 1 ⊗ S(p, x')`, and the pinned readings carry the centre slices along the blocks of the cell
pin passage, `P_q (Σ_p K(p, q) ⊗ S(p, x)) = S(q, x) P_q` (Lemma 15.17: the transported index; no constancy of the centre
slices across the pins); the factors cross the
host word keeping `ℓ`, carrying the pin and moving the centre point, and the twisted pins select them. The left
leg lives in the corner of the block of the passage of the pins through `W` at the copied point pair,
`B^W(t₀, t₀) L_b B^W(t₀, t₀) = L_b` (the left leg of the chart `χ_(t₀)`, `RNatCell.cellLegL_chartPin_corner`). -/
prop_def RNatBentPieceChartsLeftFac : Prop :=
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
    ∃ (X₁ X₂ : Detectors.Alpha.AWords (LObjY)) (_ : RNatCell.cellWireWords cell X₁) (_ : RNatCell.cellWireWords cell X₂)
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
      (_ : ∀ b, passageBlock (RNatCell.cellPairPassMat cell (RNatCell.cellW cell)) (RNatCell.cellPairPt S)
          (RNatCell.cellPairPt S) * RNatCell.cellLeftLegAt cell l b *
          passageBlock (RNatCell.cellPairPassMat cell (RNatCell.cellW cell)) (RNatCell.cellPairPt S)
            (RNatCell.cellPairPt S) = RNatCell.cellLeftLegAt cell l b)
      (jL jR : Cd.PlaceQ) (sJ : Bool ⊕ (NC).τ) (jJ : Cd.PlaceQ)
      (Kk : Type) (_ : Fintype Kk) (wt : Kk → Fine.wordTy (YB) ((CBaseY) (X₁ ⊗ X₂)) → ℂ)
      (Rt : Kk → ((NC).family.code sJ).H →
        Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (eR : Kk → ((NC).family.code sJ).H → ℂ) (_ : ∀ k y, Rt k y = eR k y • 1)
      (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
      (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
      (yJ : ((NC).family.code sJ).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨sJ, h⟩ jJ t ())
      (jZ : Cd.PlaceQ) (yZ : ZPJ → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
      (Sz : oneSlotPt S → ZPJ → Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (_ : ∀ (p : oneSlotPt S) (c' : ZPJ), ∑ c, BZJ c' c ⊗ₖ Sz p c =
        (1 : Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
          (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) ⊗ₖ Sz p c')
      (_ : ∀ (q' : oneSlotPt S) (c : ZPJ), PsJ q' * (∑ p : oneSlotPt S,
          (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) p q').submatrix (ehC) (ehC) ⊗ₖ Sz p c).submatrix
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) = Sz q' c * PsJ q')
      (Tz : Type) (_ : Fintype Tz) (Yz : Tz → Matrix (RbJ).Reg (RbJ).Reg ℂ)
      (πL : Tz → ((NC).family.code (Sum.inl false)).H) (πR : Tz → ((NC).family.code (Sum.inl true)).H)
      (_ : ∀ x t, aYJ x * Yz t = (if x = πL t then Yz t else 0) ∧ Yz t * aYJ x = (if x = πL t then Yz t else 0))
      (_ : ∀ y t, bYJ y * Yz t = (if y = πR t then Yz t else 0) ∧ Yz t * bYJ y = (if y = πR t then Yz t else 0))
      (κ : ZPJ → Tz → ℂ) (_ : ∀ z, ZJ z = ∑ t, κ z t • Yz t)
      (φL : S.outer.X false ≃ S.outer.X (Fine.lastTwo cell.O.sort 0))
      (φR : S.outer.X true ≃ S.outer.X (Fine.lastTwo cell.O.sort 1))
      (_ : ∀ s' : oneSlotPt S, RNatCell.cellPinsEquiv cell s' = (φL s'.1, φR s'.2))
      (_ : ∀ x, aYJ x = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0 (φL x))
      (_ : ∀ y, bYJ y = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1 (φR y))
      (Tr : oneSlotPt S → ((NC).family.code sJ).H → ((NC).family.code sJ).H → ℂ)
      (_ : ∀ (t : oneSlotPt S) (l k : ((NC).family.code sJ).H),
        (∑ h, Tr t l h • X.wirePairMoves R' (EJ) sJ k h) =
          ∑ r : oneSlotPt S, Tr r l k • (X.wirePairMoves R' (EJ) (Sum.inl false) r.1 t.1 *
            X.wirePairMoves R' (EJ) (Sum.inl true) r.2 t.2)),
      wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (((NC).family.code sJ).H × ZPJ),
        (AJz x) ⊗ₖ ((GcJ x.1 x.2.1) * Sz x.1 x.2.2)) (BIX)

set_option hygiene false in
local notation "ArG" x:max => (∑ hₐ, Tr x.1 x.2 hₐ • (a x.1.1 * b x.1.2 * C hₐ * (a x.1.1 * b x.1.2)))

set_option hygiene false in
local notation "AzG" x:max => ((∑ hₐ, Tr x.1 x.2.1 hₐ • (a x.1.1 * b x.1.2 * C hₐ * (a x.1.1 * b x.1.2))) * Zm x.2.2)

/-- **The combined factors at the pins, over any matrices** (Lemma 15.17): for pins `F_s` that are
products of commuting orthogonal place idempotents read through `φL`, `φR`, factors `a_x b_y C_h a_x b_y` combined
along the row coefficients `T` and times a centre point `Z_c` in the span of factors under single pins, the scalar
factors on the word of the slices pass the pinned readings, the combined factors cross the host keeping the middle
coordinate, carrying the pin and moving the centre point, and the pins select them on both sides. -/
theorem pieceChartsLeftFac_algebra {ι η ν μ TL TR U0 U1 Hs Zc Tz Kk : Type}
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype ν] [DecidableEq ν] [Fintype μ]
    [DecidableEq μ] [Fintype TL] [DecidableEq TL] [Fintype TR] [DecidableEq TR] [DecidableEq U0] [DecidableEq U1]
    [Fintype Hs] [DecidableEq Hs] [Fintype Zc] [Fintype Tz]
    (F : TL × TR → Matrix ι ι ℂ) (g0 : U0 → Matrix ι ι ℂ) (g1 : U1 → Matrix ι ι ℂ) (eP : TL × TR ≃ U0 × U1)
    (hT : (∀ s, F s = g0 (eP s).1 * g1 (eP s).2) ∧
      (∀ x x', g0 x * g0 x' = if x = x' then g0 x else 0) ∧
      (∀ y y', g1 y * g1 y' = if y = y' then g1 y else 0) ∧
      (∀ x y, g0 x * g1 y = g1 y * g0 x))
    (φL : TL ≃ U0) (φR : TR ≃ U1) (hφ : ∀ s, eP s = (φL s.1, φR s.2))
    (a : TL → Matrix ι ι ℂ) (b : TR → Matrix ι ι ℂ) (hpL : ∀ x, a x = g0 (φL x)) (hpR : ∀ y, b y = g1 (φR y))
    (C : Hs → Matrix ι ι ℂ) (Tr : TL × TR → Hs → Hs → ℂ)
    (Zm : Zc → Matrix ι ι ℂ) (Yz : Tz → Matrix ι ι ℂ) (πL : Tz → TL) (πR : Tz → TR)
    (hYL : ∀ x t, a x * Yz t = (if x = πL t then Yz t else 0) ∧ Yz t * a x = (if x = πL t then Yz t else 0))
    (hYR : ∀ y t, b y * Yz t = (if y = πR t then Yz t else 0) ∧ Yz t * b y = (if y = πR t then Yz t else 0))
    (κ : Zc → Tz → ℂ) (hZs : ∀ z, Zm z = ∑ t, κ z t • Yz t)
    (Wp : RefPassage ι η ℂ) (Kb : TL × TR → TL × TR → Matrix η η ℂ) (BZ : Zc → Zc → Matrix η η ℂ)
    (hcross0 : ∀ x : (TL × TR) × Hs, rightCutMat Wp (ArG x) =
      ∑ z : (TL × TR) × Hs, (ArG z) ⊗ₖ (if z.2 = x.2 then Kb x.1 z.1 else 0))
    (hZm : ∀ c, rightCutMat Wp (Zm c) = ∑ c', Zm c' ⊗ₖ BZ c' c)
    (Ps : TL × TR → Matrix ν μ ℂ) (ae : μ ≃ η × ν) (Rt : Kk → Hs → Matrix ν ν ℂ) (eR : Kk → Hs → ℂ)
    (hRt : ∀ k y, Rt k y = eR k y • 1) :
    (∀ q' k y, Ps q' * ((1 : Matrix η η ℂ) ⊗ₖ Rt k y).submatrix ae ae = Rt k y * Ps q') ∧
    (∀ x : (TL × TR) × (Hs × Zc), rightCutMat Wp (AzG x) =
      ∑ z : (TL × TR) × (Hs × Zc), (AzG z) ⊗ₖ
        ((if z.2.1 = x.2.1 then Kb x.1 z.1 else 0) * BZ z.2.2 x.2.2)) ∧
    (∀ s (x : (TL × TR) × (Hs × Zc)), F s * AzG x = if s = x.1 then AzG x else 0) ∧
    (∀ s (x : (TL × TR) × (Hs × Zc)), AzG x * F s = if s = x.1 then AzG x else 0) := by
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hT
  have hFs : ∀ s, F s = a ((Equiv.refl (TL × TR)) s).1 * b ((Equiv.refl (TL × TR)) s).2 := by
    intro s
    rw [hT1 s, hφ s, hpL, hpR]
    rfl
  have ha' : ∀ x x', a x * a x' = if x = x' then a x else 0 := by
    intro x x'
    rw [hpL x, hpL x', hT2 (φL x) (φL x')]
    by_cases hx : x = x'
    · subst hx
      simp
    · rw [if_neg (φL.injective.ne hx), if_neg hx]
  have hb' : ∀ y y', b y * b y' = if y = y' then b y else 0 := by
    intro y y'
    rw [hpR y, hpR y', hT3 (φR y) (φR y')]
    by_cases hy : y = y'
    · subst hy
      simp
    · rw [if_neg (φR.injective.ne hy), if_neg hy]
  have hab' : ∀ x y, a x * b y = b y * a x := by
    intro x y
    rw [hpL x, hpR y]
    exact hT4 (φL x) (φR y)
  have hsel := Fine.pins_select_sandwichFactors F a b (Equiv.refl (TL × TR)) hFs ha' hb' hab' C
  have hsel1 : ∀ s (q : (TL × TR) × Hs), F s * (a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) =
      if s = q.1 then a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2) else 0 := hsel.1
  have hsel2 : ∀ s (q : (TL × TR) × Hs), (a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) * F s =
      if s = q.1 then a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2) else 0 := hsel.2
  have hZL : ∀ x z, a x * Zm z = Zm z * a x := Fine.comm_of_pinSpan_all a Yz πL hYL κ Zm hZs
  have hZR : ∀ y z, b y * Zm z = Zm z * b y := Fine.comm_of_pinSpan_all b Yz πR hYR κ Zm hZs
  have hZF : ∀ s zc, Zm zc * F s = F s * Zm zc := by
    intro s zc
    rw [hFs s, ← Matrix.mul_assoc (Zm zc), ← hZL, Matrix.mul_assoc _ (Zm zc), ← hZR, ← Matrix.mul_assoc]
  have key : ∀ (G : (TL × TR) × (Hs × Zc) → Matrix (ι × η) (ι × η) ℂ),
      ∑ z, G z = ∑ w : (TL × TR) × Hs, ∑ c, G (w.1, (w.2, c)) := by
    intro G
    simp only [Fintype.sum_prod_type]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q' k y
    rw [hRt k y]
    exact Fine.mul_kron_one_smul_one _ _ _
  · rintro ⟨p, lc, zc⟩
    show rightCutMat Wp ((ArG ((p, lc))) * Zm zc) = _
    rw [← rightCutMat_mul_rightCutMat, hcross0 (p, lc), hZm zc, Finset.sum_mul_sum]
    refine Eq.trans ?_ (key _).symm
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [← Matrix.mul_kronecker_mul]
  · rintro s ⟨p, lc, zc⟩
    show F s * ((ArG ((p, lc))) * Zm zc) = if s = p then (ArG ((p, lc))) * Zm zc else 0
    have h1 : F s * (ArG ((p, lc))) = if s = p then ArG ((p, lc)) else 0 :=
      Fine.pins_select_rowComb F (fun q => a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) hsel1 Tr s (p, lc)
    rw [← Matrix.mul_assoc (F s) (ArG ((p, lc))) (Zm zc), h1]
    by_cases e : s = p
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e, Matrix.zero_mul]
  · rintro s ⟨p, lc, zc⟩
    show (ArG ((p, lc))) * Zm zc * F s = if s = p then (ArG ((p, lc))) * Zm zc else 0
    have h1 : (ArG ((p, lc))) * F s = if s = p then ArG ((p, lc)) else 0 :=
      Fine.rowComb_mul_pins_select F (fun q => a q.1.1 * b q.1.2 * C q.2 * (a q.1.1 * b q.1.2)) hsel2 Tr s (p, lc)
    rw [Matrix.mul_assoc (ArG ((p, lc))) (Zm zc) (F s), hZF, ← Matrix.mul_assoc, h1]
    by_cases e : s = p
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e, Matrix.zero_mul]

set_option maxHeartbeats 5200000 in
/-- The step `rnatBentPieceChartsLeftColZ_of_factors` at any inputs `B` of the host of the cell. -/
theorem rnatBentPieceChartsLeftColZ_of_factors_at :
    bodies_at% RNatBentPieceChartsLeftFac RNatBentPieceChartsLeftColSlotsZ := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B hfac hc hpiece hw hc₀ c₀ hc0 hζ a ha hsl
  take_chain [X₁, X₂, h₁, h₂, r, l, hr, hl, hAd, hcomm, hz, Xm, hRm, hLeft17, jL, jR, sJ, jJ, Kk, finK, wt, Rt, eR,
    hRt, yL, hyL, yR, hyR, yJ, hyJ, jZ, yZ, hyZ, Sz, hZpin, hPScov, Tz, finTz, Yz, πL, πR, hYL, hYR,
    κ, hZs, φL, φR, hφ, hpL, hpR, Tr, hA, hPc] :=
    crossApp% hfac @hc @hpiece @hw @hc₀ @c₀ @hc0 @hζ @a @ha @hsl
  have hT := RNatCell.cellTwistedPins_placeFactors cell (NC) R' X (EJ) (gJ)
  have hcross0 := fun x => RNatCell.rightCutMat_cellHost_rowComb_keep cell (cellCodes cell Lc) L R' X (EJ) (HBJ) (hhJ)
      ((PremC).hH.trans (RNatCell.fusedBend_hostWord_pairs (X := X) (E := EJ)))
      (RNatCell.wireKept_rword_hostBlocks (Y := cell)) (lawsbJ) sJ jL jR jJ
      (((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC) (Set.range wemb)).letterCentral
        hc0.1) yL hyL yR hyR yJ hyJ Tr hA x
  have hZm := fun c => X.rightCutMat_host_image R' (EJ) (lawsbJ) (Sum.inr RNatSort.centre) jZ
      RecordDatum.letterCentral_unit yZ hyZ (hhwJ) c
  have hG := crossApp% (@pieceChartsLeftFac_algebra) (RbJ).Reg
      (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) (WordIdx (RbJ).letterDim (vWJ a))
      (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a))
      (S.outer.X false) (S.outer.X true) (S.outer.X (Fine.lastTwo cell.O.sort 0))
      (S.outer.X (Fine.lastTwo cell.O.sort 1)) (((NC).family.code sJ).H) ZPJ Tz Kk
      (inferInstance : Fintype (RbJ).Reg) (inferInstance : DecidableEq (RbJ).Reg)
      (inferInstance : Fintype (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)))
      (inferInstance : Fintype (WordIdx (RbJ).letterDim (vWJ a)))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim (vWJ a)))
      (inferInstance : Fintype (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)))
      (inferInstance : Fintype (S.outer.X false)) (inferInstance : DecidableEq (S.outer.X false))
      (inferInstance : Fintype (S.outer.X true)) (inferInstance : DecidableEq (S.outer.X true))
      (inferInstance : DecidableEq (S.outer.X (Fine.lastTwo cell.O.sort 0)))
      (inferInstance : DecidableEq (S.outer.X (Fine.lastTwo cell.O.sort 1)))
      (inferInstance : Fintype ((NC).family.code sJ).H) (inferInstance : DecidableEq ((NC).family.code sJ).H)
      (inferInstance : Fintype ZPJ) finTz
      (fun s' : oneSlotPt S => FsJ s') (RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0)
      (RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1) (RNatCell.cellPinsEquiv cell) hT φL φR hφ
      (fun x => aYJ x) (fun y => bYJ y) hpL hpR
      (fun h => ((RbJ).rightMul ((RbJ).prod c₀ (yJ h))).map X.L.complexEmbedding) Tr
      (fun z => ZJ z) Yz πL πR hYL hYR κ hZs
      ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1))
      (fun p p' : oneSlotPt S => (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) p p').submatrix (ehC) (ehC))
      (fun c' c => BZJ c' c) hcross0 hZm (fun q' : oneSlotPt S => PsJ q')
      (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a)) Rt eR hRt
  exact kex% hvJ huJ hhJ X₁ X₂ h₁ h₂ r l hr hl hAd hcomm hz Xm hRm (((NC).family.code sJ).H) ZPJ Kk inferInstance
      inferInstance inferInstance inferInstance inferInstance wt Rt (fun p c => Sz p c) (fun c' c => BZJ c' c)
      (fun x => AJz x) hPc hG.1 hZpin hPScov hG.2.1 hG.2.2.1 hG.2.2.2

/-- **The charts of the pieces at the code columns from their sandwiched factors combined along the row coefficients**
(Lemmas 13.19 and 15.17). -/
theorem rnatBentPieceChartsLeftColZ_of_factors (h : RNatBentPieceChartsLeftFac) :
    RNatBentPieceChartsLeftColSlotsZ := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hpiece hw hc₀ c₀ hc0 hζ a ha hsl
  kernel_exact crossApp% (@rnatBentPieceChartsLeftColZ_of_factors_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR
    @inL @S @cell @Lc @L @J @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav
    @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ (bix_of% hpiece)
    (crossApp% (@h) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L @J @hLc @hNc @hper @Hz @hLz
      @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC
      @hnat @Rr @rd @hδ)
    @hc @hpiece @hw @hc₀ @c₀ @hc0 @hζ @a @ha @hsl

end SymPlGH.Evaluation.Odd.Record
