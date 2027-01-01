module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommOwn
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotTranslation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceConjOne
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyField
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorJCellMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSelectorCore
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSelectorLeafParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentHostPassC
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartThree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPieceCentreReading
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartTwo
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartSelector
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceOrbitReading
public import SymPlGH.Evaluation.Odd.Record.SandwichPlacesVacuum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceUUnitary
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceUWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairHostWords
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePairScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadersLive
public import SymPlGH.Evaluation.Odd.Record.OwnCodesDiag
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurnedComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSymmHost
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassWhole
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

@[expose] public section

attribute [local simp] Function.swap

/-!
# The commutation of a cut slot piece with the whole turned left action at a central cut (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

At the cell's own codes, let `e` be central and let a slot piece be live at `e`. With `v` the place pair `vSel` of the
cut of the piece at `e`, and `e` passing the vacuum projection of the host at `v`, the reader of the piece cut by `e`
commutes with the whole turned left action of `v` (`rnatBentSlotsCommLeftAt`). The proof uses only the centrality
of `e` and its passage at `v`:
* the pinned comparison-code factor cut by `e` commutes with the chart of the whole turned left action at every vacuum
  `v` passed by `e` (`rnatBentJCopyFactorLeftAt`);
* the uncut centre chart acts on that factor as a left multiplier in the span of the left multiplications, carried
  through the host at every vacuum (`rnatBentCentreSelectorLeftAt`);
* at `v = vSel` the old places of the head cut sit at the twisted pins of the shift of `v`
  (`RNatCell.HeadsAtOpened.sandwichPlaces_vSel`).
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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC Notation.PremC
  Notation.EJ Notation.IbJ_WbJ_etc Notation.vWJ Notation.gJ_gJX Notation.aYJ_bYJ_etc Notation.PckJ_2 Notation.HW8J
  Notation.SJc_HJc Notation.SLc_eWc Notation.XJ1_WsJ Notation.HostYc_AZJ Notation.PremCX_vWJX

set_option hygiene false in
local notation "hhwJX" => (show (PremCX).Cw.vacua.host v = HW8J from
  (PremCX).hH.trans (RNatCell.fusedBend_hostWord_pairs (X := X) (E := EJ)))

open scoped Notation.Rbc_dWc_etc

/-- **Commuting with two matrices, a matrix commutes with their product.** -/
theorem slotsCommAt_mul_comm {n : Type} [Fintype n] [DecidableEq n] {Z A B : Matrix n n ℂ} (hA : Z * A = A * Z)
    (hB : Z * B = B * Z) : Z * (A * B) = A * B * Z := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

/-- **A place action transported along an equality of its matrix.** -/
theorem slotsCommAt_placeAction_congr {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y]
    {A A' : Matrix Y (K.H × Y) ℂ} (h : K.PlaceAction A) (e : A = A') : K.PlaceAction A' := by
  cases e
  exact h

open scoped Notation.NCD

section Bent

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

open scoped Notation.lawsb_3 Notation.Cfc Notation.Ob_2

/-- The cell's passD hypothesis, elaborated at a general code family. -/
abbrev CellBentInputs.slotPassD {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}
    (I : CellBentInputs Y Np R' X E hK hO) : Prop :=
  ∀ v b, I.data.bp.passD v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassD₀ Y N R' X E hK hO b)

/-- The cell's passDv hypothesis, elaborated at a general code family. -/
abbrev CellBentInputs.slotPassDv {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}
    (I : CellBentInputs Y Np R' X E hK hO) : Prop :=
  ∀ v b, I.data.bp.passDv v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassDv₀ Y N R' X E hK hO b)

/-- The cell's chart hypothesis, elaborated at a general code family. -/
abbrev CellBentInputs.slotChart {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}
    (I : CellBentInputs Y Np R' X E hK hO) : Prop :=
  ∀ v b, I.data.bp.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b)

end RNatCell

end Bent

/-- Commutation of a cut slot reader with a left action, at general words. -/
abbrev slotReaderCommL {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    (h u v : List (Fin R.letters)) (φ : R.OMap u v) (z : R.Reg → L.K) (Θ : R.OMap u u)
    (W : (⟨h⟩ : WordCat laws) ⊗ (⟨v⟩ : WordCat laws) ⟶ ⟨v⟩) : Prop :=
  ((⟨h⟩ : WordCat laws) ◁ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ)) ≫ W =
    W ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ)

set_option maxHeartbeats 6400000 in
/-- **The pinned comparison-code factor of a live slot piece cut by a central `e` at a vacuum passed by `e`**, at inputs
`B` of the host whose passages and charts are the twisted ones of the cell
(Lemma 15.17): for the matrix `P` of the piece, the coordinate matrix of the reading of its
fused letter on the wire word, the conjugate by `P` of the pinned comparison-code factor cut by `e` commutes with the
chart of the whole turned left action of `v`. -/
theorem rnatBentJCopyFactorLeftAt_inputs :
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
    (hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO)
    (_ : B.slotPassD)
    (_ : B.slotChart)
    (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (e : (RbJ).Reg → (IbJ).L.K) (hcen : (RbJ).IsCentral e) (v : (PremC).Cw.vacua.V)
    (hc₀p : RecordDatum.ocut (RbJ) e ((PremC).Cw.vacua.e v) = RecordDatum.rcut (lawsbJ) e ((PremC).Cw.vacua.e v))
    (a : Fin (IbJ).datum.slotMatePieces)
    (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp)
    (jL jR jJ : Cd.PlaceQ) (_ : jL = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 0)
    (_ : jR = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 1)
    (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
    (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
    (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    (yJ : HJc → (RbJ).Reg → X.L.K)
    (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
    (Pm : Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
    (hsd : (PremC).Fl.side dWJ (base := baseWJ) a = true)
    (hpw : vWJ a = [RecordDatum.wireDual, RecordDatum.wire])
    (_ : Pm = (X.wirePieceU R' (EJ) B.data.UL ((IbJ).datum.smBase a)).submatrix
      (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hpw)) id)
    (_ : ∀ i j, X.L.complexEmbedding (B.data.UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)
    (_ : Pm * Pmᴴ = 1) (_ : Pmᴴ * Pm = 1),
    ChartCommL (wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ v (PremC).hH
        ((PremC).Fl.side dWJ (base := baseWJ) a)))
      ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host v))
      (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host v) (vWJ a))
      (pieceConj Pm (XJ1))
  := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B hpD hcB hc hw hc₀ e hcen v hc₀p a sp hp
    jL jR jJ hjL hjR yL hyL yR hyR yJ hyJ Pm hsd hpw hP hUL hPU hPI
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, hLeq, hDf⟩ := hD
  have hVp := fun t m => @rfl _ ((cellCodes cell Lc t).passV m)
  let g0 := (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v
  subst hLeq
  have hlc := RNatCell.CellBentInputs.wholeTurnedR_legComm_ofLegs_own B hpD hcB
    (RNatCell.realizedBridge_cellSorts cell hper' Hg Hz' comp hB) (J R').1.legs
  refine hlc.elim fun Hw h₁ => h₁.elim fun χ h₂ => h₂.elim fun hw' h₃ => h₃.elim fun c h₄ => ?_
  refine h₄.1.elim fun t₀ ht => ?_
  have ht₀ := ht.1
  have hct := ht.2
  refine h₄.2.elim fun hχ h₅ => ?_
  have hρ := h₅.1
  have hHw := h₅.2.2.2.2.1
  have hNr := h₅.2.2.2.2.2.2.2.1
  have hNl := h₅.2.2.2.2.2.2.2.2.1
  have hA := h₅.2.2.2.2.2.2.2.2.2
  have hcz : c ≠ 0 := by
    rw [← hct]
    exact (map_ne_zero _).2 ht₀
  have hUU := submatrix_rows_unitary Pm (csdJ).symm hPU hPI
  have hT : [RecordDatum.fusedX (Rbc) dWc true, RecordDatum.fusedY (Rbc) dWc true] =
      [RecordDatum.wireDual, RecordDatum.wire] := by
    kernel_exact hpTJ
  obtain ⟨⟨_ | _ | n, hn⟩, ii⟩ := sp
  · have hρ0 := slotsCommAt_placeAction_congr ((J R').1.hρ 0) (congrFun hρ 0)
    have hsel0 := RNatCell.pieceSel_zero B.data.UL a ii hp hsd hpw Pm hP hPU hPI
    have hU := hsel0.1
    have hfe := hsel0.2.2.2
    have r := app_unchecked% @RNatCell.chartCommL_bentJMem_zero q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s))
      pair S C finite (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport)
      cell _ _ _ _ L Cd k' R' _ _ X (EJ) hK hO
      B.data.cw.vacua B.data.bp B.data.ξ v B.data.hH g0 Hw χ hχ hHw hNr hNl
      (app_unchecked% hA v B.data.ξ B.data.hH) hw'
      (RNatCell.sortCopyField_jCopy L R' X (EJ) 0 hK hO hDf hR) jL jR hjL hjR yL hyL yR hyR c hcz hρ0
      _ hsd (WordIdx (RbJ).letterDim [baseWJ a])
      (inferInstance : Fintype (WordIdx (RbJ).letterDim [baseWJ a]))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim [baseWJ a])) Pm
      (fun x => ((Equiv.cast (congrArg (fun b => WordIdx (RbJ).letterDim [RecordDatum.wemb b])
        (RecordDatum.smBase_eq_of_slot hp))).trans (X.fusedWireEquiv (EJ))).symm
          (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hpTJ)) x)) hU
      hUU.1 hUU.2 hT ⇑(RecordDatum.slotWordEquiv (WbJ) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) ⟨0, hn⟩))
      hfe e hcen hc₀p jJ yJ hyJ
      (fun h =>
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct ⟨0, hn⟩ h)
      (fun h =>
        ResolvedChargedData.extendedReadersOfOpened_legAct X (J R').1.toOpenedCompReaders hmem
          ((J R').2.1 X) ⟨0, hn⟩ hρ h)
    kernel_exact r
  · have hρ1 := slotsCommAt_placeAction_congr ((J R').1.hρ 1) (congrFun hρ 1)
    have hsel1 := RNatCell.pieceSel_one B.data.UL hUL hper' a ii hp hsd hpw Pm hP
    have hU1 := hsel1.1
    have hgU := fun x => @rfl _ (X.wireWordEquiv R' (EJ) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hpTJ)) x))
    have r := app_unchecked% @RNatCell.chartCommL_bentJMem_one q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s))
      pair S C finite (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport)
      cell _ _ _ _ L Cd k' R' _ _ X (EJ) hK hO
      cell.M hVp B.data.cw.vacua B.data.bp B.data.ξ v B.data.hH g0 Hw χ hχ hHw hNr hNl
      (app_unchecked% hA v B.data.ξ B.data.hH) hw'
      (RNatCell.sortCopyField_jCopy L R' X (EJ) 1 hK hO hDf hR) jL jR hjL hjR yL hyL yR hyR c hcz hρ1
      _ hsd (WordIdx (RbJ).letterDim [baseWJ a])
      (inferInstance : Fintype (WordIdx (RbJ).letterDim [baseWJ a]))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim [baseWJ a])) Pm
      (fun x : WordIdx (RbJ).letterDim [RecordDatum.fusedX (RbJ) dWJ true, RecordDatum.fusedY (RbJ) dWJ true] =>
        (Equiv.cast (α := WordIdx (RbJ).letterDim
          [RecordDatum.fusedX (RbJ) dWJ true, RecordDatum.fusedY (RbJ) dWJ true])
          (β := Fin q × (Fin q × Unit)) (by kernel_exact (congrArg (WordIdx (RbJ).letterDim) (hpTJ)))) x)
      (RecordDatum.slotWordEquiv (WbJ) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) ⟨1, hn⟩))
      hU1 hUU.1 hUU.2 hT hgU e hcen hc₀p jJ yJ hyJ
      (fun h =>
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct ⟨1, hn⟩ h)
      (fun h =>
        ResolvedChargedData.extendedReadersOfOpened_legAct X (J R').1.toOpenedCompReaders hmem
          ((J R').2.1 X) ⟨1, hn⟩ hρ h)
    kernel_exact r
  · exact absurd hn (by change ¬ (n + 2 < 2); omega)

set_option maxHeartbeats 6400000 in
/-- **The pinned comparison-code factor of a live slot piece cut by a central `e` at a vacuum passed by `e`**
(Lemma 15.17): for the matrix `P` of the piece, the coordinate matrix of the reading of its
fused letter on the wire word, the conjugate by `P` of the pinned comparison-code factor cut by `e` commutes with the
chart of the whole turned left action of `v`. -/
theorem rnatBentJCopyFactorLeftAt :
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
    (hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (hc : FusedSlotCountsAt (BIX).data.dB X (EbC))
    (hw : (BIX).data.cw.vacua.ProjRuleOn (BIX).data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) ((BIX).data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) ((BIX).data.c₀ i)))
    (e : (RbJ).Reg → (IbJ).L.K) (hcen : (RbJ).IsCentral e) (v : (PremCX).Cw.vacua.V)
    (hc₀p : RecordDatum.ocut (RbJ) e ((PremCX).Cw.vacua.e v) = RecordDatum.rcut (lawsbJ) e ((PremCX).Cw.vacua.e v))
    (a : Fin (IbJ).datum.slotMatePieces)
    (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp)
    (jL jR jJ : Cd.PlaceQ) (_ : jL = RNatCell.cellPlace cell (NC) R' X (EJ) (gJX) 0)
    (_ : jR = RNatCell.cellPlace cell (NC) R' X (EJ) (gJX) 1)
    (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
    (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
    (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    (yJ : HJc → (RbJ).Reg → X.L.K)
    (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
    (Pm : Matrix (WordIdx (RbJ).letterDim (vWJX a)) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
    (hsd : (PremCX).Fl.side dWJ (base := baseWJ) a = true)
    (hpw : vWJX a = [RecordDatum.wireDual, RecordDatum.wire])
    (_ : Pm = (X.wirePieceU R' (EJ) (BIX).data.UL ((IbJ).datum.smBase a)).submatrix
      (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hpw)) id)
    (_ : ∀ i j, X.L.complexEmbedding ((BIX).data.UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)
    (_ : Pm * Pmᴴ = 1) (_ : Pmᴴ * Pm = 1),
    ChartCommL (wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremCX).bp (PremCX).ξ v (PremCX).hH
        ((PremCX).Fl.side dWJ (base := baseWJ) a)))
      ((RbJ).wordPassC (lawsbJ) ((PremCX).Cw.vacua.host v))
      (appendEquiv (RbJ).letterDim ((PremCX).Cw.vacua.host v) (vWJX a))
      (pieceConj Pm (XJ1))
  := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen v hc₀p a sp hp jL jR jJ
    hjL hjR yL hyL yR hyR yJ hyJ Pm hsd hpw hP hUL hPU hPI
  exact @rnatBentJCopyFactorLeftAt_inputs q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd
    k' R' X hmem H HL LR
    hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ (BIX) (fun _ _ => by kernel_refl)
    (fun _ _ => by kernel_refl) hc hw hc₀ e hcen v hc₀p a sp hp jL jR jJ hjL hjR yL hyL yR hyR yJ hyJ Pm hsd hpw hP hUL
    hPU hPI

set_option maxHeartbeats 6400000 in
/-- **The centre acts on the pinned factor of a slot piece cut by a central `e` as a left multiplier carried through
the host** (Lemma 15.17): at every vacuum `v`, the uncut centre chart acts on the pinned factor cut by `e` as
`A ⊗ 1` for `A` in the span of the left multiplications, and `A` passes through the host of `v`. -/
theorem rnatBentCentreSelectorLeftAt :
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
    (hD : ∃ (hper' : 2 < 2 ^ s) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
      (Hz' : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
      (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
      (∀ j, cell.SortBridged (comp j) hper') ∧ Lc = cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd ∧
        ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ X.L.complexEmbedding.range)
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
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (e : (RbJ).Reg → (IbJ).L.K) (hcen : (RbJ).IsCentral e) (v : (PremC).Cw.vacua.V)
    (a : Fin (IbJ).datum.slotMatePieces),
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    ∀ (jL jR jJ jZ : Cd.PlaceQ) (_ : jL = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 0)
      (_ : jR = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 1)
      (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
      (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
      (yJ : HJc → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
      (yZ : ZPJ → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
      (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
      (hwZ : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostYc).obj)
      (_ : ρZ = fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j),
      (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ t : (oneSlotPt S × HJc) × ZPJ,
        (aYJ t.1.1.1 * bYJ t.1.1.2 * ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.1.2))).map X.L.complexEmbedding *
          ZJ t.2) ⊗ₖ (SLc false t.1.1.1 * SLc true t.1.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
            (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc →
      ∃ A : Matrix (RbJ).Reg (RbJ).Reg ℂ, A ∈ Submodule.span ℂ (Set.range (RbJ).leftMulC) ∧
        XJ1 * (∑ z : ZPJ, ZJ z ⊗ₖ ((placeSlice (Y := WsJ) (ρZ sp.1) z)ᴴ).submatrix eWc eWc) =
          (A ⊗ₖ (1 : Matrix _ _ ℂ)) * XJ1 ∧
        rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host v)) A =
          A ⊗ₖ (1 : Matrix _ _ ℂ)) (BIX) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO
    hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen v a sp hp jL jR jJ
    jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ hrd
  subst hρZ
  have hca : ∀ (x : ((NC).family.code (Sum.inl false)).H) (y : ((NC).family.code (Sum.inl true)).H),
      (RbJ).leftMulC e * (aYJ x * bYJ y) = (aYJ x * bYJ y) * (RbJ).leftMulC e := fun x y =>
    slotsCommAt_mul_comm (RecordDatum.leftMulC_comm_rightMul_map (lawsbJ) hcen _)
      (RecordDatum.leftMulC_comm_rightMul_map (lawsbJ) hcen _)
  have hzero : ((∀ x, aYJ x = 0) ∨ (∀ y, bYJ y = 0) ∨ (∀ h, ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ h))).map
      X.L.complexEmbedding = 0) ∨ ∀ z, ZJ z = 0) → ∃ A : Matrix (RbJ).Reg (RbJ).Reg ℂ,
        A ∈ Submodule.span ℂ (Set.range (RbJ).leftMulC) ∧
        XJ1 * (∑ z : ZPJ, ZJ z ⊗ₖ ((placeSlice (Y := WsJ) (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
          (AZJ) sp.1) z)ᴴ).submatrix eWc eWc) = (A ⊗ₖ (1 : Matrix _ _ ℂ)) * XJ1 ∧
        RecordDatum.rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremCX).Cw.vacua.host v)) A =
          A ⊗ₖ (1 : Matrix _ _ ℂ) := fun h0 =>
    ⟨0, Submodule.zero_mem _,
      BentSelector.pinned_zero eWc (fun x => aYJ x) (fun x => SLc false x) (fun y => bYJ y) (fun y => SLc true y)
        (fun h => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ h))).map X.L.complexEmbedding)
        (fun h => (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 h)
        (fun z => ZJ z) (fun z => (placeSlice (Y := WsJ) (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
          (AZJ) sp.1) z)ᴴ) ((RbJ).leftMulC e) h0,
      RecordDatum.rightCutMat_zero _⟩
  refine (ResolvedChargedData.liftedPlace_cases (EJ) (Sum.inl false) jL yL hyL).elim
    (fun hL' => hL'.elim fun iL hL => ?_) (fun hL0 => hzero (Or.inl hL0))
  refine (ResolvedChargedData.liftedPlace_cases (EJ) (Sum.inl true) jR yR hyR).elim
    (fun hR' => hR'.elim fun iR hRr => ?_) (fun hR0 => hzero (Or.inr (Or.inl hR0)))
  refine (ResolvedChargedData.liftedPlace_cases (EJ) (SJc) jJ yJ hyJ).elim
    (fun hJ' => hJ'.elim fun iJ hJ => ?_) (fun hJ0 => hzero (Or.inr (Or.inr (Or.inl hJ0))))
  refine (ResolvedChargedData.liftedPlace_cases (EJ) (Sum.inr RNatSort.centre) jZ yZ hyZ).elim
    (fun hZ' => hZ'.elim fun iZ hZz => ?_) (fun hZ0 => hzero (Or.inr (Or.inr (Or.inr hZ0))))
  have hG := (J R').1.sel hwZ X (J R').1.toOpenedCompReaders hmem ((J R').2.1 X) rfl _ rfl
  refine hG.elim fun Gs hG₁ => ?_
  have hsel := hG₁.1
  have hcomm := hG₁.2.1
  have hpass := hG₁.2.2
  have h1 := hsel sp.1 iJ (iL, iR) iZ
  have h2 := hcomm sp.1 iJ (iL, iR) iZ
  have h3 := hpass sp.1 iJ (iL, iR) iZ
  have hr := h2.symm.trans h1
  have hcG := ResolvedChargedData.leftMulC_comm_blockSum (EJ) hcen (Gs sp.1 iJ (iL, iR) iZ)
  have hmain := BentSelector.pinned_selector_of_eq eWc (fun x => aYJ x)
    (fun x => rightMulM X.mB (R'.copyImage (Sum.inl false) iL x)) (fun x => SLc false x) (fun y => bYJ y)
    (fun y => rightMulM X.mB (R'.copyImage (Sum.inl true) iR y)) (fun y => SLc true y)
    (fun h => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ h))).map X.L.complexEmbedding)
    (fun h => rightMulM X.mB (R'.copyImage (SJc) iJ h))
    (fun h => (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 h)
    (fun z => ZJ z) (fun z => rightMulM X.mB (R'.copyImage (Sum.inr RNatSort.centre) iZ z))
    (fun z => (placeSlice (Y := WsJ) (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L
      (AZJ) sp.1) z)ᴴ) ((RbJ).leftMulC e) (∑ β, Gs sp.1 iJ (iL, iR) iZ β • X.blockE β)
    hL hRr hJ hZz hca hcG (by kernel_exact hr)
  have hp := ResolvedChargedData.rightCutMat_bendWire_wirePairs X (EJ) (X.bendWireDatum_laws (EJ) false)
    h3 _ hhwJX
  exact ⟨∑ β, Gs sp.1 iJ (iL, iR) iZ β • X.blockE β,
    ResolvedChargedData.blockSum_mem_span_leftMulC (EJ) _, hmain, by kernel_exact hp⟩

set_option maxHeartbeats 6400000 in
/-- **The commutation of a slot piece cut by a central `e` with the whole turned left action at its place pair**
(Lemmas 15.16, 15.17 and 15.24): for `e` central, a slot piece live at `e`, `v` the place
pair `vSel` of its cut and `e` passing the vacuum projection of `v`, the reader cut by `e` commutes with the whole
turned left action of `v`. -/
theorem rnatBentSlotsCommLeftAt :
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
    (hHZ : cell.CentreCutsTurned L H) (hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (e : (RbJ).Reg → (IbJ).L.K) (hcen : (RbJ).IsCentral e) (a : Fin (IbJ).datum.slotMatePieces)
    (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp)
    (hsl : sp.2.val < (IbJ).datum.readerCount sp.1) (v : (PremC).Cw.vacua.V)
    (_ : v = RNatCell.HeadsAtOpened.vSel cell H HL LR e a)
    (_ : RecordDatum.ocut (RbJ) e ((PremC).Cw.vacua.e v) = RecordDatum.rcut (lawsbJ) e ((PremC).Cw.vacua.e v)),
    RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
    slotReaderCommL (lawsbJ) ((PremC).Cw.vacua.host v) [baseWJ a] (vWJ a)
      ((PremC).Fl.pieceφ dWJ (PremC).hfl a) e (rdWJ a)
      (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ v (PremC).hH ((PremC).Fl.side dWJ (base := baseWJ) a))) (BIX)
 := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen a sp hp hsl v hv hVe
    ha
  have hpl : RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp hsl (gJX) := by
    rw [hv]
    exact RNatCell.HeadsAtOpened.sandwichPlaces_vSel hHA e hcen a sp hp hsl ha
  have hg : ∀ s' x, MatOverL X.L (Cd.gmat s' x) := fun s' x => RNatCell.centreEntries_gmat hE s' x
  have hwZ : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostYc).obj := by
    kernel_exact congrArg (fun c : LeftOpenedCode S => c.word) hLz
  have hCR := hHZ hwZ
  have hcommA := hHZc hwZ
  have hex := hCR.2.2.2 sp.1 (H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).2
  refine hex.elim fun iL hex₁ => hex₁.elim fun iR hex₂ => hex₂.elim fun xz hcut => ?_
  have hpos := hpl (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j) iL iR xz hcut
  have hposL := hpos.1
  have hposR := hpos.2
  have key := RNatCell.HeadsAtOpened.slotPiece_pinned_reading_at (cell := cell) (H := H) (HL := HL) (LR := LR) hR hg
    a sp hp hsl (ResolvedChargedData.srtJ (L := L) sp.1) ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1) (Equiv.refl _)
    (fun _ _ => rfl) (gJX) (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j) iL iR xz hcut
    (hCR.2.2.1 sp.1 iL iR xz) (hcommA sp.1 xz iL iR _) hposL hposR
  refine key.elim fun yL k₁ => k₁.elim fun hyL k₂ => k₂.elim fun yR k₃ => k₃.elim fun hyR k₄ =>
    k₄.elim fun yJ k₅ => k₅.elim fun hyJ k₆ => k₆.elim fun yZ k₇ => k₇.elim fun hyZ k₈ => ?_
  have hrd := k₈.1
  have hflB : (PremCX).Fl.fl (baseWJ a) = [dWJ, (RbJ).dual dWJ] := by
    kernel_exact X.wireFl_eq_of_not_wire R' (EJ) _ (RecordDatum.not_wire_wemb ((IbJ).datum.smBase a))
  have hsdT : (PremCX).Fl.side dWJ (base := baseWJ) a = true := by
    kernel_exact decide_eq_true hflB
  have hF1 := app_unchecked% (@rnatBentJCopyFactorLeftAt q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k'
    R' X hmem H HL LR
    hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen v hVe a sp hp
    ⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ ⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩
    ⟨ResolvedChargedData.srtJ (L := L) sp.1, (Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)⟩
    hposL hposR yL hyL yR hyR yJ hyJ) ((BIX).data.pieceU a) hsdT
    ((BIX).data.pairWord_side_eq a) ((BIX).data.pieceU_eq_wirePieceU a) (BIX).data.hUL
    ((BIX).data.pieceU_unitary a) ((BIX).data.pieceU_isometry a)
  have hS := @rnatBentCentreSelectorLeftAt q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k'
    R' X hmem H HL LR hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen
    v a sp hp
    ⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ ⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩
    ⟨ResolvedChargedData.srtJ (L := L) sp.1, (Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)⟩
    ⟨Sum.inr RNatSort.centre, (Fintype.equivFin _).symm xz⟩ hposL hposR yL hyL yR hyR yJ hyJ yZ hyZ
    (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j) hwZ rfl hrd
  refine hS.elim fun A hS₁ => ?_
  have hAs := hS₁.1
  have hsel := hS₁.2.1
  have hpass := hS₁.2.2
  have hA := chartCommL_of_pass
    (wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremCX).bp (PremCX).ξ v (PremCX).hH
      ((PremCX).Fl.side dWJ (base := baseWJ) a)))
    ((RbJ).wordPassC (lawsbJ) ((PremCX).Cw.vacua.host v))
    (appendEquiv (RbJ).letterDim ((PremCX).Cw.vacua.host v) (vWJX a)) A hpass
    (wordMatChart_comm_leftSpan (lawsbJ) (RecordVacua.wholeFusedLact (PremCX).bp (PremCX).ξ v (PremCX).hH
      ((PremCX).Fl.side dWJ (base := baseWJ) a)) A hAs)
  have hLA : ∀ s' : oneSlotPt S, (RbJ).leftMulC e * (aYJ s'.1 * bYJ s'.2) =
      (aYJ s'.1 * bYJ s'.2) * (RbJ).leftMulC e := fun s' =>
    slotsCommAt_mul_comm (RecordDatum.leftMulC_comm_rightMul_map (lawsbJ) hcen _)
      (RecordDatum.leftMulC_comm_rightMul_map (lawsbJ) hcen _)
  have hfac := leftMul_sum_kron_pinned ((RbJ).leftMulC e) (fun s' : oneSlotPt S => aYJ s'.1 * bYJ s'.2)
    (fun h : HJc => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ h))).map X.L.complexEmbedding) (fun z : ZPJ => ZJ z)
    hLA (fun s' : oneSlotPt S => SLc false s'.1 * SLc true s'.2)
    (fun h : HJc => (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 h)
    (fun z : ZPJ => (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1))
      (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) sp.1) z)ᴴ) eWc
  let X₂ := ∑ z : ZPJ, ZJ z ⊗ₖ ((placeSlice (Y := WsJ)
    (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) sp.1) z)ᴴ).submatrix eWc eWc
  have hprod : ((RbJ).leftMulC e ⊗ₖ (1 : Matrix _ _ ℂ)) * (RbJ).unitValC (lawsbJ) (rdWJ a) = XJ1 * X₂ := by
    refine Eq.trans (congrArg (fun M => ((RbJ).leftMulC e ⊗ₖ (1 : Matrix _ _ ℂ)) * M) hrd) ?_
    kernel_exact hfac
  kernel_exact app_unchecked% @pieceLeft_comm_of_selector X.L (RbJ) (lawsbJ)
    ((PremCX).Cw.vacua.host v) [baseWJ a] (vWJX a) ((PremCX).Fl.pieceφ dWJ (PremCX).hfl a)
    (RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := (PremCX).Fl) (PremCX).hfl a) e hcen
    (rdWJ a) (RecordDatum.obimod_wireSmReader (W := WbJ) (IbJ).laws (hWbJ) a)
    ((BIX).data.pieceU a) ((BIX).data.unitValC_pieceφ a)
    (RecordVacua.wholeFusedLact (PremCX).bp (PremCX).ξ v (PremCX).hH
      ((PremCX).Fl.side dWJ (base := baseWJ) a)) (XJ1) X₂ A hprod hsel hF1 hA

end SymPlGH.Evaluation.Odd.Record
