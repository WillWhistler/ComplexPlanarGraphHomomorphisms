module

public import SymPlGH.Paper.Section15PiecesChartDualLocalPair
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceLiftCoarse
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceLiftLaws
public import SymPlGH.Paper.Section15Lemma1572CellClosings

/-!
# Lemma 15.72 at the cells: the two summands of an active pair and their signed reading

At the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`, and at a cell of the odd route.

* `zeroAlgTheta_isLiftMap_holds`: the maps `Θ_(l,r)` of `𝔄̲` at the places of `𝒪` are maps of the calculus of the lifts
  (the coarse labels act on `𝔄̲` by maps of the calculus, Lemma 15.58 (11c), Lemma 15.46);
* `cutSummand_places_cell`: at a cut `e` of `𝒞` with signed coordinates, the two numbered summands of every active pair
  lie, cut by `e`, at one place of `𝒪`;
* `chartPairSigned_cell`: in every signed coordinates at `e`, the signed reading of the domain `𝖠` at every active
  pair, `d` the residual dimension of the cell.

Paper: Lemma 15.72 (Step 8, (ii)); Lemma 15.71 (Step 8); Lemma 15.58 (11c); Lemma 15.46.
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
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **The maps `Θ_(l,r)` are maps of the calculus of the lifts** (Lemma 15.72, Step 8): at every place `(l, r)` of
`𝒪`, `l` of the first sort and `r` of the second, the map `Θ_(l,r)` of `𝔄̲` is a map of the calculus of the lifts,
since the coarse labels of both sorts act on `𝔄̲` by maps of the calculus (Lemma 15.58 (11c), Lemma 15.46). -/
theorem zeroAlgTheta_isLiftMap_holds (O : OuterOpening (shoreFamily M)) :
    ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
        (B' := gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
        (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r) :=
  zeroAlgTheta_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R
    (coarseLabelActLaws_holds M xfer roots conj keep positive d lxfer hpc false)
    (coarseLabelActLaws_holds M xfer roots conj keep positive d lxfer hpc true)
    (coarseLabelActRealisable_holds M xfer roots conj keep positive d lxfer hpc hper false)
    (coarseLabelActRealisable_holds M xfer roots conj keep positive d lxfer hpc hper true) O

end Family

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

/-- **The two summands of an active pair lie at one place, at a cell** (Lemma 15.72, Step 8): at a cut `e` of `𝒞`
and signed coordinates at `e`, numbered summands `i`, `j` on which the chart of a piece does not vanish lie, cut by
`e`, at one place `(l, r)` of `𝒪`. -/
theorem cutSummand_places_cell (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e)) :
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) →
      ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
        CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e i l r ∧
        CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e j l r := by
  intro i j ha
  have hw := chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc Rs O hC
  exact cutSummand_common_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
    Rs O hc (zeroAlgPass_leftMulR_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc Rs hc hC) hw K
    (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O)
    (zeroAlgThetaCutIdeal_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O
      hc.2.1 hc.1 hw) Yc.jFineCut (hostDB_pos Yc) (hostDB_eq_jFineCut_vacuum Yc)
    (G := pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) i j ha

/-- **The signed reading of the domain at every active pair, at a cell** (Lemma 15.72, Step 8 and (ii)): at a cut `e`
of `𝒞`, in every signed coordinates at `e`, the domain `𝖠` at numbered summands `i`, `j` on which the chart of a
piece does not vanish is read in the graded product of two summand fibres of the dimension `d`, `d` the residual
dimension. -/
theorem chartPairSigned_cell (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e)) :
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) →
      ChartPairSigned Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs x e K i j
        (Yc.hostDB : ℂ) :=
  fun i j ha => (chart_dual_local_pair Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
    hper Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
    (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O) x hc hC i j ha K).2

end Cell

end SymPlGH.Paper.Section15Steps
