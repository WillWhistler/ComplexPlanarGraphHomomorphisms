module

public import SymPlGH.Paper.Section15Lemma1571Printed
public import SymPlGH.Paper.Section15Lemma1572PrintedStubs
public import SymPlGH.Paper.Section15PiecesChartUnitBetween
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeInputs
public import SymPlGH.Paper.Section15CountsLemma
public import SymPlGH.Paper.Section15CentreSummandNonempty

/-!
# Lemma 15.71 (Step 8: the algebra of a piece) in full

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, over `ℂ`: a piece `Y`
(the range of the projection `G = Θ_x` of a numbered label of `J`) and a central projection `e` of `𝒩` in `𝒞` on
which the closed diagrams of the lifts are scalars, with `eY ≠ 0`.

* `chartActive_of_labels_fix`: a pair of numbered summands whose labels (the label numbered `i` at the first letter,
  the label numbered `j` at the second) both fix the cut piece `eY` is a pair on which the chart does not vanish;
* `Lemma1571Full`: the statement of Lemma 15.71 at a cell: the clauses of the lemma, with the pair between whose
  summands the piece lies, `i` and `j` with both labels fixing `eY`, and that pair unique;
* `lemma_15_71_full_atCell`: `Lemma1571Full` at a cell with its codes and their cross laws;
* `lemma_15_71_printed_full`: **Lemma 15.71** at the printed objects.

Paper: Lemma 15.71; Lemma 15.72 (Step 8).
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
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Family

open SymPlGH.Evaluation.Odd.Codes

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW₁" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "JW₁" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC₁" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG₁" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-- **A pair whose two labels fix the cut piece is active** (Lemma 15.71, *the two summands of a piece*): if the
label of the centre numbered `i`, at the first letter, and the label numbered `j`, at the second, both fix the cut
piece `eY ≠ 0`, the chart does not vanish on the domain `𝖠` at `(i, j)`: the labels of an active pair fix `eY`, and
labels of the centre with different numbers are orthogonal. -/
theorem chartActive_of_labels_fix (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hne : LC₁ e (GG₁ x) ≠ 0) {i j : Cs.X centreSortJ}
    (h₁ : centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i * LC₁ e (GG₁ x) = LC₁ e (GG₁ x))
    (h₂ : centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j * LC₁ e (GG₁ x) = LC₁ e (GG₁ x)) :
    ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (GG₁ x) a ≠ 0 := by
  obtain ⟨i₀, j₀, ha⟩ := pieceChartDomain_active M xfer roots conj keep positive d lxfer hpc R x hc hC hne
  obtain ⟨hi, hj, -⟩ := centreLabels_fix_cutPiece_of_active M xfer roots conj keep positive d lxfer hpc R O x hc hC
    hdiag hne i₀ j₀ ha
  have hJ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hZ₁ : ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code centreSortJ).PlaceAction
      (actionThrough (K := (ZW₁).code) (K' := (JW₁).code)
        (centreJLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) :=
    bundleCode_placeAction_through (W := (ZW₁)) (W' := (JW₁)) hJ
      (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  have hZ₂ : ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code centreSortJ).PlaceAction
      (actionThrough (K := (ZW₁).code) (K' := (JW₁).code)
        (centreRightLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) :=
    bundleCode_placeAction_through (W := (ZW₁)) (W' := (JW₁)) hJ
      (centreRightLift_isLift M xfer roots conj keep positive d hpc)
      centreRightMap_mul centreRightMap_unit centreRightMap_frob
  have hii : i = i₀ := by
    by_contra hne'
    apply hne
    have h := R.openedProj_mul hZ₁ i i₀
    simp only [hne', ↓reduceIte] at h
    rw [← h₁, ← hi, ← Matrix.mul_assoc]
    change centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
      centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i₀ * _ = _
    unfold centreLabelFirst
    rw [h, Matrix.zero_mul]
  have hjj : j = j₀ := by
    by_contra hne'
    apply hne
    have h := R.openedProj_mul hZ₂ j j₀
    simp only [hne', ↓reduceIte] at h
    rw [← h₂, ← hj, ← Matrix.mul_assoc]
    change centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
      centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j₀ * _ = _
    unfold centreLabelSecond
    rw [h, Matrix.zero_mul]
  subst hii hjj
  exact ha

end Family

/-! ### Lemma 15.71 at the cells -/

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
local notation "CDS" => ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
  Yc.lxfer hpc Rs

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
/-- **Lemma 15.71 at a cell**: for a piece `Y = ran G` and a central projection `e` of `𝒩` in `𝒞` on which the closed
diagrams of the lifts are scalars, with `eY ≠ 0`: the clauses of Lemma 15.71 (`lemma_15_71_printed`), at the pair
`(i, j)` between whose summands the piece lies, that is, the label of the centre numbered `i`, acting at the first
letter, and the label numbered `j`, acting at the second, both fix `eY` (equivalently, the chart does not vanish on
the domain `𝖠` at `(i, j)`), and this holds for exactly one pair. -/
def Lemma1571Full : Prop :=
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
        ∃ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) ∧
          zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i ≠ 0 ∧ zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e j ≠ 0 ∧
          (∀ ω : CutSignedCoords (Kc e), ∀ Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks,
            (∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i = Z.z l) ∧ ∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω j = Z.z l) ∧
          (∀ a ∈ Dom e i j, ChN e (GG x) a ∈ CPA e (GG x)) ∧
          (∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (S : Matrix (Z₀).L (Z₀).L ℂ) (u₀ : (Z₀).L → ℂ),
            (∀ a b, ChN e (GG x) a * ChN e (GG x) b =
              ChN e (GG x) (liftChartProduct (frobRegAlg Rs) (frobRefPass Rs (U₀)) μ a b)) ∧
            (∀ a, (ChN e (GG x) a)ᴴ = ChN e (GG x) (liftChartStar (frobRegAlg Rs) (frobRefPass Rs (U₀)) S a)) ∧
            ChN e (GG x) (chartPure (frobRegAlg Rs).unit u₀) = LCt e (GG x)) ∧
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
set_option maxHeartbeats 1600000 in
/-- **Lemma 15.71 at a cell with its codes and their cross laws**: `Lemma1571Full`, with the dimension `d² tr L_e`
of the domain and the Gram scalar on it at the active pair (Step 8), the trace `d` of a nonzero numbered summand in
the fibre algebra, and the unit of `𝖠` sent to `eG`, all proved at the cell. -/
theorem lemma_15_71_full_atCell : Lemma1571Full Yc hper hpc Rs O := by
  intro x e hc hC hdiag hne
  refine ⟨lemma_15_71_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O (chartDomain_finrank_cell Yc hper hpc Rs O)
      (chartGram_scalar_cell Yc hper hpc Rs O)
      (fun hc hC _ ω i _ => (summandElt_τ_vacuum Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut i).trans (hostDB_eq_jFineCut_vacuum Yc))
      (pieceChart_unit_between Yc hpc Rs O) x e hc hC hdiag hne, fun i j => ⟨fun ha => ?_, fun h => ?_⟩,
    fun i j i' j' ha ha' => chartActivePair_unique_cell Yc hpc Rs O x hc hC hdiag hne ha ha'⟩
  · obtain ⟨h₁, h₂, -⟩ := centreLabels_fix_cutPiece_of_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
      Yc.d.conjMirror Yc.lxfer hpc Rs O x hc hC hdiag hne i j ha
    exact ⟨h₁, h₂⟩
  · exact chartActive_of_labels_fix Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
      O x hc hC hdiag hne h.1 h.2

end Cell

/-! ### Lemma 15.71 -/

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.71 (Step 8: the algebra of a piece)**: at every cell of every support pair of a two-power cyclic
presentation of period `2 ^ s`, `1 < s` (the period at least four), of finite type with conjugation roots, at every
place, at the family of Lemma 15.67(a) with every numbering adjoined, `Lemma1571Full`. -/
theorem lemma_15_71_printed_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1571Full cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_71_full_atCell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O

end SymPlGH.Paper.Section15Steps
