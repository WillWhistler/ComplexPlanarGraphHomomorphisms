module

public import SymPlGH.Paper.Section15Lemma1572CellClosings
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeFinal
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeIdeal
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceLiftLaws
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceLiftCoarse
public import SymPlGH.Paper.Section15PiecesChartDualFromPlaces
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesPtrLeftCell

/-!
# Lemma 15.75 at a cell: the facts of Lemma 15.72 on the cuts of the pieces

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`:

* `cutSummand_common_place_cell`: at a cut below the left end projection of a piece, the two numbered summands of an
  active pair lie, cut by the cut, at one place (Lemma 15.72, Step 8);
* `chartDual_inputs_cell`: an active pair at every nonzero cut of a piece with its domain projection and the closed
  Gram of the chart a nonzero multiple of it, and at every cut below the left end projection of a piece and every
  pair of numbered summands on which the chart does not vanish, the reading of the algebra of the cut piece as
  `End(ℂ^{p|q})`, `p + q = d` the residual dimension, in every signed coordinates (Lemma 15.72(ii)).

Paper: Lemma 15.72 (Step 8, (ii)); Lemma 15.75.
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
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
  (O : OuterOpening (shoreFamily Yc.M))

include hper in
/-- **The two summands of an active pair of a cell lie at one place** (Lemma 15.72, Step 8): at a cut `e` below the
left end projection of a piece, numbered summands on which the chart does not vanish lie, cut by `e`, at one place
`(l, r)`. -/
theorem cutSummand_common_place_cell : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ),
    IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) e →
    leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0 →
    ∀ i j, (∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) →
      ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
        CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e i l r ∧ CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e j l r := by
  intro x e he _ i j ha
  have hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hC := he.1
  have hagree := wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC
  let ω : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e) := SignedCoordsAt.cutSignedCoords_printed Yc.M Yc.xfer Yc.roots
    Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ⟨e, hc, hagree⟩ O he he.2.2.2.2.1
  have hΘ := zeroAlgTheta_isLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
    (coarseLabelActLaws_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc false)
    (coarseLabelActLaws_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc true)
    (coarseLabelActRealisable_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper false)
    (coarseLabelActRealisable_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper true) O
  exact cutSummand_common_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O hc
    (zeroAlgPass_leftMulR_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc hC) hagree ω hΘ
    (zeroAlgThetaCutIdeal_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O hc.2.1 hc.1 hagree) Yc.jFineCut (hostDB_pos Yc)
    (hostDB_eq_jFineCut_vacuum Yc) (G := pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) i j ha

include hper Hg Hz comp kc Dd Lc a₀ in
/-- **The facts of Lemma 15.72 on the cut pieces of a cell** (Lemma 15.72, Step 8 and (ii)): an active pair at every
nonzero cut of a piece below its left end projection, with its domain projection an orthogonal projection and the
closed Gram of the cut chart a nonzero multiple of it; and at every such cut and every pair of numbered summands on
which the chart does not vanish, in every signed coordinates the algebra of the cut piece is read as `End(ℂ^{p|q})`,
`p + q = d` the residual dimension. -/
theorem chartDual_inputs_cell :
    ChartGramActiveLetters Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O ∧
      ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ),
        IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) b →
        leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs b (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0 →
        ∀ i j, (∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs b i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs b (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) →
          ∀ ω : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs b),
            CutPieceSignedReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ω x b i j Yc.hostDB :=
  chart_dual_from_places Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
    (fun x => SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x)
    (fun x => SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x)
    (cutSummand_common_place_cell Yc hper hpc Rs O)

end SymPlGH.Paper.Section15Steps
