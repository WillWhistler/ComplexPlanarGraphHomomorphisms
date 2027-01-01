module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotsCommAt
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorJCellRMem
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockWordNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommR
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSortPremises
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

@[expose] public section

attribute [local simp] Function.swap

/-!
# The commutation of a cut slot piece with the whole turned right action at a central cut (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

The right form of `rnatBentSlotsCommLeftAt`: for `e` central, a slot piece live at `e` and `v` the place pair `vSel` of
its cut, the reader of the piece cut by `e` commutes with the whole turned right action of `v`
(`rnatBentSlotsCommRightAt`), from the pinned comparison-code factor cut by `e` at any vacuum
(`rnatBentJCopyFactorRightAt`) and the uncut centre chart acting on it as a left multiplier
(`rnatBentCentreSelectorRightAt`).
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
  Notation.EJ Notation.IbJ_WbJ_etc Notation.vWJ Notation.gJ_gJX Notation.aYJ_bYJ_etc Notation.PckJ_2 Notation.SJc_HJc
  Notation.SLc_eWc Notation.XJ1_WsJ Notation.HostYc_AZJ Notation.PremCX_vWJX Notation.NCD

/-- Decide a proved equality at the abstract letter type. -/
private theorem slots_decide_word_eq {n : ℕ} {x y : List (Fin n)} (h : x = y) : decide (x = y) = true :=
  decide_eq_true h

/-- Commutation of a cut slot reader with a right action, at general words. -/
abbrev slotReaderCommR {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    (h u v : List (Fin R.letters)) (φ : R.OMap u v) (z : R.Reg → L.K) (Θ : R.OMap u u)
    (W : (⟨v⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨v⟩) : Prop :=
  ((wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) ▷ (⟨h⟩ : WordCat laws)) ≫ W =
    W ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ)

set_option maxHeartbeats 16000000 in
/-- **The pinned comparison-code factor of a live slot piece cut by `e` commutes with the whole turned right action**
at every vacuum `v`, at inputs `B` of the host whose passages and charts are the twisted ones of the cell
(Lemma 15.17). -/
theorem rnatBentJCopyFactorRightAt_inputs :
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
    (_ : B.slotPassDv)
    (_ : B.slotChart)
    (hc : FusedSlotCountsAt B.data.dB X (EbC))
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
      ChartCommR (wordMatChart (lawsbJ) (RecordVacua.wholeFusedRact (PremC).bp (PremC).ξ v (PremC).hH
          ((PremC).Fl.side dWJ (base := baseWJ) a)))
        (appendEquiv (RbJ).letterDim (vWJ a) ((PremC).Cw.vacua.host v))
        (pieceConj (B.data.pieceU a) (∑ t : oneSlotPt S × HJc,
          ((aYJ t.1.1 * bYJ t.1.2) * ((RbJ).leftMulC e *
            ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SLc false t.1.1 * SLc true t.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.2).submatrix
              eWc eWc)) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO
    hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B hpDv hcB hc hw hc₀ e _ v a sp hp
    jL jR jJ
    jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ hrd
  have hflB : B.data.fl.fl (baseWJ a) = [dWJ, (RbJ).dual dWJ] := by
    kernel_exact X.wireFl_eq_of_not_wire R' (EJ) _ (RecordDatum.not_wire_wemb ((IbJ).datum.smBase a))
  have hs0 : B.data.fl.side dWJ (base := baseWJ) a = true := by
    kernel_exact slots_decide_word_eq hflB
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, hLeq, hDe⟩ := hD
  have hVp := fun t m => @rfl _ ((cellCodes cell Lc t).passV m)
  let g0 := (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v
  subst hLeq
  have hlg := (J R').1.legs
  refine hlg.elim fun Hw h₁ => h₁.elim fun χ h₂ => h₂.elim fun hwk h₃ => h₃.elim fun c h₄ => ?_
  have hcv := h₄.1
  refine h₄.2.elim fun hχ h₅ => ?_
  have hρeq := h₅.1
  have hHw := h₅.2.2.2.2.1
  have hc_l := h₅.2.2.2.2.2.1
  have hχE := h₅.2.2.2.2.2.2
  have hbr := RNatCell.realizedBridge_cellSorts cell hper' Hg Hz' comp hB
  have hNr := RNatCell.cellNatural_cellLegRW_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X (EJ) hbr hχ hχE
  have hNl := RNatCell.cellNatural_cellLegLW_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X (EJ) hbr hχ hχE
  have hAll := fun v ξ hH => B.wholeTurnedL_legComm hpDv hcB hNB hNC
    (RNatCell.obimod_cellBlockE_own cell hLc L R' X (EJ) hK hO false) v ξ hH χ hc_l hχ hNl
  have hcne : c ≠ 0 := by
    obtain ⟨t, ht, rfl⟩ := hcv
    exact (map_ne_zero _).2 ht
  have hA := app_unchecked% hAll v B.data.ξ B.data.hH
  obtain ⟨l, i⟩ := sp
  rcases l with ⟨_ | _ | n, hl⟩
  · have hF := RNatCell.sortCopyField_jCopy L R' X (EJ) 0 hK hO hDe hR
    have hPA := slotsCommAt_placeAction_congr ((J R').1.hρ 0) (congrFun hρeq 0)
    have hleg := fun h => ResolvedChargedData.extendedReadersOfOpened_legAct X (J R').1.toOpenedCompReaders hmem
      ((J R').2.1 X) 0 hρeq h
    have hz := RNatCell.pieceSel_zero B.data.UL a i hp hs0
      (B.data.pairWord_side_eq a) (B.data.pieceU a) (B.data.pieceU_eq_wirePieceU a)
      (B.data.pieceU_unitary a) (B.data.pieceU_isometry a)
    have hU := hz.1
    have hUU := hz.2.1
    have hiso := hz.2.2.1
    have hco := hz.2.2.2
    have hT : [RecordDatum.fusedX (X.bendWireDatum (EJ) false) (RecordDatum.wireDual (R := X.fusedDatum (EJ))) true,
        RecordDatum.fusedY (X.bendWireDatum (EJ) false) (RecordDatum.wireDual (R := X.fusedDatum (EJ))) true] =
        [RecordDatum.wireDual, RecordDatum.wire] := by
      kernel_refl
    have r := app_unchecked% @RNatCell.chartCommR_bentJMem_zero q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s))
      pair S C finite (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport)
      cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L Cd k' R' ((NCD).points R') ((NCD).readers R') X (EJ) hK hO
      B.data.cw.vacua B.data.bp B.data.ξ v B.data.hH g0 Hw χ hχ hHw hNr hNl hA hwk hF jL jR hjL hjR yL hyL yR hyR
      c hcne hPA (B.data.fl.side dWJ (base := baseWJ) a) hs0 (WordIdx (RbJ).letterDim [baseWJ a])
      (inferInstance : Fintype (WordIdx (RbJ).letterDim [baseWJ a]))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim [baseWJ a])) (B.data.pieceU a)
      (fun x => ((Equiv.cast (congrArg (fun b => WordIdx (RbJ).letterDim [RecordDatum.wemb b])
        (RecordDatum.smBase_eq_of_slot hp))).trans (X.fusedWireEquiv (EJ))).symm
          (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hT) x)) hU hUU hiso hT
      ⇑(RecordDatum.slotWordEquiv (WbJ) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) ⟨0, hl⟩)) hco e jJ yJ hyJ
      (fun h =>
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct ⟨0, hl⟩ h)
      (fun h =>
        ResolvedChargedData.extendedReadersOfOpened_legAct X (J R').1.toOpenedCompReaders hmem
          ((J R').2.1 X) ⟨0, hl⟩ hρeq h)
    kernel_exact r
  · have hF := RNatCell.sortCopyField_jCopy L R' X (EJ) 1 hK hO hDe hR
    have hPA := slotsCommAt_placeAction_congr ((J R').1.hρ 1) (congrFun hρeq 1)
    have hleg := fun h => ResolvedChargedData.extendedReadersOfOpened_legAct X (J R').1.toOpenedCompReaders hmem
      ((J R').2.1 X) 1 hρeq h
    have ho := RNatCell.pieceSel_one B.data.UL B.data.hUL hper a i hp hs0
      (B.data.pairWord_side_eq a) (B.data.pieceU a) (B.data.pieceU_eq_wirePieceU a)
    have hU1 := ho.1
    have hco1 := ho.2
    have hUI := submatrix_rows_unitary (B.data.pieceU a) (Equiv.cast (congrArg (fun b => WordIdx
    (RbJ).letterDim
        [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b]) hs0)).symm
      (B.data.pieceU_unitary a) (B.data.pieceU_isometry a)
    have hUU := hUI.1
    have hiso := hUI.2
    have hT : [RecordDatum.fusedX (X.bendWireDatum (EJ) false) (RecordDatum.wireDual (R := X.fusedDatum (EJ))) true,
        RecordDatum.fusedY (X.bendWireDatum (EJ) false) (RecordDatum.wireDual (R := X.fusedDatum (EJ))) true] =
        [RecordDatum.wireDual, RecordDatum.wire] := by
      kernel_refl
    have hgU := fun x => @rfl _ (X.wireWordEquiv R' (EJ) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hT) x))
    have r := app_unchecked% @RNatCell.chartCommR_bentJMem_one q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s))
      pair S C finite (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport)
      cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L Cd k' R' ((NCD).points R') ((NCD).readers R') X (EJ) hK hO
      cell.M hVp B.data.cw.vacua B.data.bp B.data.ξ v B.data.hH g0 Hw χ hχ hHw hNr hNl hA hwk hF jL jR hjL hjR
      yL hyL yR hyR c hcne hPA (B.data.fl.side dWJ (base := baseWJ) a) hs0 (WordIdx (RbJ).letterDim [baseWJ a])
      (inferInstance : Fintype (WordIdx (RbJ).letterDim [baseWJ a]))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim [baseWJ a])) (B.data.pieceU a)
      (fun x : WordIdx (RbJ).letterDim [RecordDatum.fusedX (RbJ) dWJ true, RecordDatum.fusedY (RbJ) dWJ true] =>
        (Equiv.cast (α := WordIdx (RbJ).letterDim
          [RecordDatum.fusedX (RbJ) dWJ true, RecordDatum.fusedY (RbJ) dWJ true])
          (β := Fin q × (Fin q × Unit)) (by kernel_exact (congrArg (WordIdx (RbJ).letterDim) hT))) x)
      (RecordDatum.slotWordEquiv (WbJ) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) ⟨1, hl⟩))
      hU1 hUU hiso hT hgU e jJ yJ hyJ
      (fun h =>
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct ⟨1, hl⟩ h)
      (fun h =>
        ResolvedChargedData.extendedReadersOfOpened_legAct X (J R').1.toOpenedCompReaders hmem
          ((J R').2.1 X) ⟨1, hl⟩ hρeq h)
    kernel_exact r
  · exact absurd hl (by change ¬ (n + 2 < 2); omega)

set_option maxHeartbeats 6400000 in
/-- **The pinned comparison-code factor of a live slot piece cut by `e` commutes with the whole turned right action**
at every vacuum `v` (Lemma 15.17). -/
theorem rnatBentJCopyFactorRightAt :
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
    (a : Fin (IbJ).datum.slotMatePieces),
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    ∀ (jL jR jJ jZ : Cd.PlaceQ) (_ : jL = RNatCell.cellPlace cell (NC) R' X (EJ) (gJX) 0)
      (_ : jR = RNatCell.cellPlace cell (NC) R' X (EJ) (gJX) 1)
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
      ChartCommR (wordMatChart (lawsbJ) (RecordVacua.wholeFusedRact (PremCX).bp (PremCX).ξ v (PremCX).hH
          ((PremCX).Fl.side dWJ (base := baseWJ) a)))
        (appendEquiv (RbJ).letterDim (vWJX a) ((PremCX).Cw.vacua.host v))
        (pieceConj ((BIX).data.pieceU a) (∑ t : oneSlotPt S × HJc,
          ((aYJ t.1.1 * bYJ t.1.2) * ((RbJ).leftMulC e *
            ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SLc false t.1.1 * SLc true t.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.2).submatrix
              eWc eWc)) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen v a sp hp jL jR jJ
    jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ hrd
  exact @rnatBentJCopyFactorRightAt_inputs q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd
    k' R' X hmem H HL LR
    hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ (BIX) (fun _ _ => by kernel_refl)
    (fun _ _ => by kernel_refl) hc hw hc₀ e hcen v a sp hp jL jR jJ jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ
    hrd

set_option maxHeartbeats 6400000 in
/-- **The centre acts on the pinned factor of a slot piece cut by a central `e` as a left multiplier** at every vacuum
(Lemma 15.17). -/
theorem rnatBentCentreSelectorRightAt :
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
          (A ⊗ₖ (1 : Matrix _ _ ℂ)) * XJ1) (BIX) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO
    hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen v a sp hp jL jR jJ
    jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ hrd
  refine (@rnatBentCentreSelectorLeftAt q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k'
    R' X hmem H HL LR hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen
    v a sp hp jL jR jJ jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ hrd).elim fun A hA₁ => ?_
  exact ⟨A, hA₁.1, hA₁.2.1⟩

set_option maxHeartbeats 6400000 in
/-- **The commutation of a slot piece cut by a central `e` with the whole turned right action at its place pair**
(Lemmas 15.16, 15.17 and 15.24). -/
theorem rnatBentSlotsCommRightAt :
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
    slotReaderCommR (lawsbJ) ((PremC).Cw.vacua.host v) [baseWJ a] (vWJ a)
      ((PremC).Fl.pieceφ dWJ (PremC).hfl a) e (rdWJ a)
      (RecordVacua.wholeFusedRact (PremC).bp (PremC).ξ v (PremC).hH ((PremC).Fl.side dWJ (base := baseWJ) a))) (BIX)
 := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen a sp hp hsl v hv _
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
  have hF1 := @rnatBentJCopyFactorRightAt q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd
    k' R' X hmem H HL LR
    hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen v a sp hp
    ⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ ⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩
    ⟨ResolvedChargedData.srtJ (L := L) sp.1, (Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)⟩
    ⟨Sum.inr RNatSort.centre, (Fintype.equivFin _).symm xz⟩ hposL hposR yL hyL yR hyR yJ hyJ yZ hyZ
    (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j) hwZ rfl hrd
  have hS := @rnatBentCentreSelectorRightAt q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd
    k'
    R' X hmem H HL LR hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ e hcen
    v a sp hp
    ⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ ⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩
    ⟨ResolvedChargedData.srtJ (L := L) sp.1, (Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)⟩
    ⟨Sum.inr RNatSort.centre, (Fintype.equivFin _).symm xz⟩ hposL hposR yL hyL yR hyR yJ hyJ yZ hyZ
    (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j) hwZ rfl hrd
  refine hS.elim fun A hS₁ => ?_
  have hAs := hS₁.1
  have hsel := hS₁.2
  have hA := chartCommR_of_kronComm
    (wordMatChart (lawsbJ) (RecordVacua.wholeFusedRact (PremCX).bp (PremCX).ξ v (PremCX).hH
      ((PremCX).Fl.side dWJ (base := baseWJ) a)))
    (appendEquiv (RbJ).letterDim (vWJX a) ((PremCX).Cw.vacua.host v)) A
    (wordMatChart_comm_leftSpan (lawsbJ) (RecordVacua.wholeFusedRact (PremCX).bp (PremCX).ξ v (PremCX).hH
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
  kernel_exact app_unchecked% @pieceRight_comm_of_selector X.L (RbJ) (lawsbJ)
    ((PremCX).Cw.vacua.host v) [baseWJ a] (vWJX a) ((PremCX).Fl.pieceφ dWJ (PremCX).hfl a)
    (RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := (PremCX).Fl) (PremCX).hfl a) e hcen
    (rdWJ a) (RecordDatum.obimod_wireSmReader (W := WbJ) (IbJ).laws (hWbJ) a)
    ((BIX).data.pieceU a) ((BIX).data.unitValC_pieceφ a)
    (RecordVacua.wholeFusedRact (PremCX).bp (PremCX).ξ v (PremCX).hH
      ((PremCX).Fl.side dWJ (base := baseWJ) a)) (XJ1) X₂ A hprod hsel hF1 hA

end SymPlGH.Evaluation.Odd.Record
