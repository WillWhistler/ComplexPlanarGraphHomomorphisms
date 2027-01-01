module

public import SymPlGH.Paper.Section15Lemma1571Cell
public import SymPlGH.Paper.Section15Lemma1571ClosedBetween
public import SymPlGH.Paper.Section15PiecesChartCanonical

/-!
# Lemma 15.71 for realisable closed diagrams

The scalar hypothesis tests exactly the closed maps of the lifts.
Every numbered summand identifies a block in signed coordinates.
The multiplication, adjoint and unit of the chart use the fixed structure maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

include hper in
/-- A numbered summand cut by `e` is idempotent. -/
private theorem closed_summandCut_mul_self (he : regAlgProd (frobRegAlg R) e e = e) (i : Cs.X centreSortJ) :
    summandCut M xfer roots conj keep positive d lxfer hpc R e i * summandCut M xfer roots conj keep positive d lxfer hpc R e i =
      summandCut M xfer roots conj keep positive d lxfer hpc R e i := by
  have hw := zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i
  have hid : zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i =
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i := by
    unfold zeroAlgSummandWord
    rw [Matrix.submatrix_mul_equiv, zeroAlgSummand_idem]
  unfold summandCut
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i), hw.2.1 e,
    Matrix.mul_assoc, hid, ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

/-- The element of a numbered summand in the fibre algebra at the cut is idempotent. -/
private theorem closed_summandElt_mul_self (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))  (i : Cs.X centreSortJ) :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mul
        (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)
        (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i) =
      summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mul_self_of_reading
    (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i)
    (closed_summandCut_mul_self M xfer roots conj keep positive d lxfer hpc hper R he i)
    (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)

end Family

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))
  (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
  (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "NCP" => IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "InC" => InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "CDS" => ClosedLiftDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
  Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LCt" => leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPL" => leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChN" => pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPA" => cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gram₀" => pieceChartGram₀ Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Agr" => chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
  Yc.d.conjMirror Yc.lxfer hpc Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "SFA" => signedFibreAlg Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SEl" => summandElt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LegDW" => KindCharts.legString (shoreKindCharts Yc.M) [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁c" => centreLabelFirst Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₂c" => centreLabelSecond Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs


include hper in
/-- Lemma 15.71 with the printed closed-diagram hypothesis, all numbered summands
and the fixed product, adjoint and unit of the lifted pair. -/
def Lemma1571PrintedClosed : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ) (hc : NCP e) (hC : InC e), CDS e → LCt e (GG x) ≠ 0 →
    (
        Nonempty (CutSignedCoords (Kc e)) ∧
        (∀ ω : CutSignedCoords (Kc e),
          Nonempty (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks ∧
          (∀ (Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks) (l : Fin Z.r),
            (summandAlg _ (Z.z l) (Z.central l) (Z.idem l) (Z.sa l)).GradedSimple ∧
              (summandAlg _ (Z.z l) (Z.central l) (Z.idem l) (Z.sa l)).N = Yc.hostDB)) ∧
        (∃ c : ℂ, c ≠ 0 ∧ ((bundleWC Yc.M (Z₀)).tensor LegDW).Realisable LegDW
          (c • chartAction Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)) ∧
        (∀ a, ChN e (GG x) a = LCt e (GG x) *
          balancedCore (frobRegAlg Rs) (doubledPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
            Yc.lxfer hpc Rs)
            (chartSliceSum (frobRegAlg Rs) (chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
              Yc.d.conjMirror hpc) a) * LCt e (GG x)) ∧
        (∀ ω : CutSignedCoords (Kc e), ∀ Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks,
          ∀ i' : Cs.X centreSortJ,
            ∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i' = Z.z l) ∧
        ∃ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) ∧
          zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i ≠ 0 ∧ zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e j ≠ 0 ∧
          (∀ ω : CutSignedCoords (Kc e), ∀ Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks,
            (∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i = Z.z l) ∧ ∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω j = Z.z l) ∧
          (∀ a ∈ Dom e i j, ChN e (GG x) a ∈ CPA e (GG x)) ∧
          PieceChartCanonical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x e ∧
          (∃ u ∈ Dom e i j, u = chartClosePoint Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j ∧ ChN e (GG x) u = LCt e (GG x) ∧
            (∀ v ∈ Dom e i j, ChN e (GG x) v = LCt e (GG x) → v = u) ∧
            0 < (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) ∧
            unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u u u =
              (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) ∧
            (∃ c : ℂ, c ≠ 0 ∧ (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u)ᴴ * chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u = c • wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs [] e ∧
              unitNormedPairing (Yc.hostDB : ℂ) c (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u) (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u) =
                (Yc.hostDB : ℂ) • wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs [] e) ∧
            SymPlGH.Evaluation.Odd.Codes.ptrR ((ChN e (GG x) u)ᴴ * ChN e (GG x) u) =
              (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs) e ∧
            ∀ a ∈ Dom e i j, ∀ b ∈ Dom e i j, pieceOpInner (ChN e (GG x) a) (ChN e (GG x) b) =
              unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u a b) ∧
          (Module.finrank ℂ (Dom e i j) : ℂ) = (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e)
    ) ∧
    (∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) ↔
      (Q₁c i * LCt e (GG x) = LCt e (GG x) ∧ Q₂c j * LCt e (GG x) = LCt e (GG x))) ∧
    (∀ i j i' j' : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      (∃ a ∈ Dom e i' j', ChN e (GG x) a ≠ 0) → i = i' ∧ j = j')


include Hg Hz comp kc Dd Lc a₀ in
set_option maxHeartbeats 3200000 in
/-- The cell case of Lemma 15.71 for realisable closed diagrams. -/
theorem lemma_15_71_of_printed_closed_atCell : Lemma1571PrintedClosed Yc hper hpc Rs O := by
  intro x e hc hC hdiag hne
  have hle := le_leftEndProj_of_printed_closed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs O x hc hdiag hne
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hne
    unfold leftCut numLeft
    rw [leftMulR_zero', Matrix.zero_kronecker, Matrix.zero_mul]
  let E : SignedCoordsAt.LiftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs :=
    ⟨e, hc, Agr hC⟩
  -- the residual dimension is that of the vacuum of a fine cut
  have hg : ((Yc.jFineCut.vacuum.V.dB : ℝ) : ℂ) = (Yc.hostDB : ℂ) := by
    rw [← Yc.hostDB_eq_fineCut Yc.jFineCut Yc.cellPadUnit_nonempty]
    push_cast
    rfl
  have hblock : ∀ ω : CutSignedCoords (Kc e), ∀ Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks,
      ∀ i' : Cs.X centreSortJ,
        ∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i' = Z.z l := by
    intro ω Z i'
    have hsp := signedFibreAlg_special Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω
    have hk := signedFibreAlg_blocks_k Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) hg
    exact eq_block_of_τ hsp Z (hostDB_pos Yc) (hk Z)
      (summandElt_evenCentral Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω i')
      (closed_summandElt_mul_self Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
        hc.2.1 hc.2.2 hc.1 (Agr hC) ω i')
      ((summandElt_τ_vacuum Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut i').trans (hostDB_eq_jFineCut_vacuum Yc))
  have hR := SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  have hr : (Yc.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne'
  refine ⟨?_, fun i j => ⟨fun ha => ?_, fun h => ?_⟩,
    fun i j i' j' ha ha' => chartActivePair_unique_of_printed
      Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper O x hc hC hdiag hr hR hne ha ha'⟩
  · refine ⟨⟨cutSignedCoords_of_printed_closed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
      Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag he0⟩, ?_, ?_, fun a => rfl, hblock, ?_⟩
    · intro ω
      have hsp := signedFibreAlg_special Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω
      have hk := signedFibreAlg_blocks_k Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) hg
      refine ⟨FinSuperStarAlgebra.nonempty_evenBlocks _, fun Z l => ?_⟩
      refine signedFibreAlg_summand_gradedSimple Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
          Yc.lxfer hpc hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) hg
          (Z.central l) (Z.idem l) (Z.sa l) ?_
      rw [Z.τ_z hsp l, hk Z l]
    · exact chartAction_word_realisable Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
    obtain ⟨i, j, ha⟩ := pieceChartDomain_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc Rs x hc hC hne
    have hsp := (rightEndProj_spec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
      (GG x)).2.1
    let ω₀ := cutSignedCoords_of_printed_closed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
      Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag he0
    have hloc := chart_dual_local_facts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc hper Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
      (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
        Rs O) x hc hC i j ha ω₀
    obtain ⟨h1, h2, -, h4, -, -⟩ := cutPiece_chart_physical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
      Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC i j hsp hR
      (SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x) hle
      hloc.1 hloc.2.1 ha
    obtain ⟨hi0, hj0⟩ := firstCut_ne_zero_of_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc Rs O x hc hC i j ha
    refine ⟨i, j, ha, hi0, hj0, fun ω Z => ⟨hblock ω Z i, hblock ω Z j⟩, h1,
      pieceChartN_canonical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc hC x, ?_, hloc.1⟩
    -- the unit of `𝖠`: the projected lifted unit, sent to the identity of the cut piece
    obtain ⟨hu, hpt, -⟩ := chart_close_point Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc hper Rs O hc hC ω₀ i j
    have hchu := pieceChart_unit_between_family_of_printed
      Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper O x hc hC hdiag hr hR hne i j ha
    set u := chartClosePoint Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j with hudef
    obtain ⟨c, hcpos, hgr⟩ := h4
    have hu0 : star u ⬝ᵥ u ≠ 0 := by
      intro h0
      have hz : u = 0 := dotProduct_star_self_eq_zero.mp h0
      apply hne
      rw [← hchu, hz, map_zero]
    -- the closure of the identity of the cut piece is `d e`
    have hidem := leftCut_pieceProj_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc Rs hc x
    have hherm : (LCt e (GG x))ᴴ = LCt e (GG x) := by
      unfold leftCut
      rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
      unfold numLeft
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
    have hptr : SymPlGH.Evaluation.Odd.Codes.ptrR ((LCt e (GG x))ᴴ * LCt e (GG x)) =
        (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs) e := by
      rw [hherm, hidem, leftCut, numLeft, codes_ptrR_kron_one_mul, hR, Matrix.mul_smul,
        ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hle]
    have htr : Matrix.trace ((LCt e (GG x))ᴴ * LCt e (GG x)) =
        (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) := by
      rw [hherm, hidem, piece_trace_leftCut x hR e, ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hle]
    have hcu : c = (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) := by
      have h := hgr u hu u hu
      rw [hchu, htr] at h
      rw [h, mul_div_cancel_right₀ _ hu0]
    -- the `𝒩`-valued pairing of the unit with itself is a multiple of `e`
    have hcol : (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u)ᴴ * chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u ∈ (Kc e).maps [] [] :=
      cutLiftCalc_comp_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hc.2.1
        hpt (cutLiftCalc_adj_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
          hc.2.2 hpt)
    obtain ⟨cu, hcu'⟩ := cutLiftCalc_closedScalars_of_printed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
      Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hdiag _ hcol
    have hcu0 : cu ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hcu'
      have h0 := (Matrix.conjTranspose_mul_self_eq_zero).mp hcu'
      have hv := eq_zero_of_vecCol_eq_zero Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        Rs _ _ h0
      apply hu0
      have hz : u = 0 := by
        funext p
        have := congrFun hv ((chartSingleLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k
          (Z₀)).symm p)
        simpa using this
      rw [hz, dotProduct_zero]
    refine ⟨u, hu, rfl, hchu, fun v hv hv' => h2 hv hu (hv'.trans hchu.symm), hcu ▸ hcpos,
      unitNormedInner_unit _ _ hu0, ⟨cu, hcu0, hcu', unitNormedPairing_unit _ hcu0 hcu'⟩, by rw [hchu, hptr],
      fun a ha' b hb => ?_⟩
    rw [pieceOpInner_eq_trace, hgr a ha' b hb, hcu]
    rfl
  · obtain ⟨h₁, h₂, -⟩ := centreLabels_fix_cutPiece_of_active_of_printed
      Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper O x hc hC hdiag hr hR hne i j ha
    exact ⟨h₁, h₂⟩
  · exact chartActive_of_labels_fix_of_printed
      Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper O x hc hC hdiag hr hR hne h.1 h.2

end Cell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- Lemma 15.71 at every cell of every support pair of a two-power cyclic
presentation of period `2 ^ s`, `1 < s` (the period at least four), of finite type with conjugation roots, at every
place, at the family of Lemma 15.67(a) with every numbering adjoined, `Lemma1571PrintedClosed`. -/
theorem lemma_15_71_printed_full_of_printed_closed :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1571PrintedClosed cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_71_of_printed_closed_atCell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O

end SymPlGH.Paper.Section15Steps
