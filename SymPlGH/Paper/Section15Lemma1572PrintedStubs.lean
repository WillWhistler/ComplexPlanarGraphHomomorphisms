module

public import SymPlGH.Paper.Section15Lemma1572ClauseFiveStubs
public import SymPlGH.Paper.Section15Lemma1572ClauseFour
public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import SymPlGH.Paper.Section15Lemma1572ClauseTwoChart
public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Paper.Section15Lemma1572CellTheta

/-!
# Lemma 15.72 at the cells: clauses (i) and (ii)

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`.

* `lemma_15_72_i_printed`: (i), from a left cut to a right cut, at every piece;
* `lemma_15_72_i_mirror_printed`: (i) from a right cut to a left cut, from the forward clause;
* `lemma_15_72_ii_printed`: (ii), the algebra of a cut piece.

Paper: Lemma 15.72.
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
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q₀ [false, true]

include Hg Hz comp kc Dd Lc a₀ in
/-- **Lemma 15.72(i)**, from a left cut to a right cut: at every piece `G`, for a central projection `e ≤ sp′` as in
Lemma 15.71 (its two actions agree on the lifts at all places, the closed diagrams of the lifts are scalars on it,
`eG ≠ 0`) there is a central projection `ẽ ≤ sp` with `eG = Gẽ`. -/
theorem lemma_15_72_i_printed : ∀ x, LeftRightAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs O x :=
  leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O

include Hg Hz comp kc Dd Lc a₀ in
/-- **Lemma 15.72(i), from a right cut to a left cut**: at every piece `G`, for a central projection `f ≤ sp` as in
Lemma 15.71 there is a central projection `f′ ≤ sp′` with `Gf = f′G`, from the forward clause and the two closures
`d L_(sp′)`, `d L_(sp)` of every piece. -/
theorem lemma_15_72_i_mirror_printed : ∀ x, RightLeftAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs O x :=
  rightLeftAt_of_leftRightAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (Yc.hostDB : ℂ) (hostDB_ne_zero_cell Yc)
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs) (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs)
    (lemma_15_72_i_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O)

include hper in
/-- **The dimension of the domain of the chart** (Lemma 15.71, Step 8): at a cut `e ≤ sp′` as in Lemma 15.71 and
numbered summands `i`, `j` on which the chart does not vanish, the domain `𝖠` has the dimension `d² tr L_e`, `d` the
residual dimension. -/
theorem chartDomain_finrank_cell (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) :
    (Module.finrank ℂ (chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j) : ℂ) = (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e) :=
  let K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e) :=
    SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs ⟨e, hc, wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
        Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC⟩ hdiag (chart_active_e_ne_zero Yc hpc Rs x i j ha)
  (chart_dual_local_facts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
    (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O) x hc hC i j ha K).1

include hper in
/-- **The Gram of the chart is a scalar on its domain** (Lemma 15.71, (15.chartgram)). -/
theorem chartGram_scalar_cell (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) :
    ∃ c : ℂ, ∀ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
      star a ⬝ᵥ pieceChartGram₀ Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x *ᵥ a = c * (star a ⬝ᵥ a) :=
  let K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e) :=
    SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs ⟨e, hc, wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
        Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC⟩ hdiag (chart_active_e_ne_zero Yc hpc Rs x i j ha)
  (chart_dual_local_facts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
    (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O) x hc hC i j ha K).2.1

include Hg Hz comp kc Dd Lc a₀ in
/-- **The signed reading of the algebra of a cut piece** (Lemma 15.72(ii)): in every signed coordinates at `e`, the
algebra of the cut piece is read as that of a graded matrix algebra `ℂ^(p|q)`, `p + q = d`. -/
theorem cutPieceSignedReading_cell (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) :
    ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
      CutPieceSignedReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e i j Yc.hostDB :=
  fun K => chart_dual_local_reading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
    hper Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
    (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O) x hc hC i j ha K hle (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x)

include Hg Hz comp kc Dd Lc a₀ in
/-- **Lemma 15.72(ii)**, the algebra of a cut piece: for a piece `G` and a central projection `e ≤ sp′` as in
Lemma 15.71 with `eG ≠ 0`, the chart `ch` maps its domain `𝖠` (the part of `e (𝒩 ⊗ 𝖠₀^♮)` at the two numbered
summands between which the piece lies) bijectively onto the algebra of the cut piece; it is a multiple of an isometry,
respects products, adjoints and units; and in every signed coordinates at `e` the algebra of the cut piece is read as
that of a graded matrix algebra `ℂ^(p|q)`, `p + q` the residual dimension. -/
theorem lemma_15_72_ii_printed : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ),
    IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e →
    InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e →
    ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e →
    regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e →
    leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0 →
    ∃ i j : Cs.X centreSortJ,
      (∀ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ∈ cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) ∧
      Set.InjOn (pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) (chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j) ∧
      (∀ T ∈ cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x), ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a = T) ∧
      (∃ c : ℂ, 0 < c ∧ ∀ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, ∀ b ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
        ((pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a)ᴴ * pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) b).trace = c * (star a ⬝ᵥ b)) ∧
      (∃ μ S u, (∀ a b, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a * pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) b = pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) (liftChartProduct (frobRegAlg Rs) (frobRefPass Rs
          (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
          (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc))) μ a b)) ∧
        (∀ a, (pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a)ᴴ = pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) (liftChartStar (frobRegAlg Rs) (frobRefPass Rs
          (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
          (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc))) S a)) ∧
        pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) (chartPure (frobRegAlg Rs).unit u) = leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) ∧
      ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
        CutPieceSignedReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e i j Yc.hostDB := by
  intro x e hc hC hdiag hle hne
  obtain ⟨i, j, ha⟩ := pieceChartDomain_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC hne
  have hsp := (rightEndProj_spec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)).2.1
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cutPiece_chart_physical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC i j hsp
    (SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x)
    (SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x) hle
    (chartDomain_finrank_cell Yc hper hpc Rs O x hc hC hdiag hle i j ha)
    (chartGram_scalar_cell Yc hper hpc Rs O x hc hC hdiag hle i j ha) ha
  exact ⟨i, j, h1, h2, h3, h4, h5, cutPieceSignedReading_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x hc hC hdiag hle i j ha⟩

end SymPlGH.Paper.Section15Steps
