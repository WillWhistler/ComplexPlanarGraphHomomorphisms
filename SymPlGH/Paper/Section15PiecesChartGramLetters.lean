module

public import SymPlGH.Paper.Section15PiecesChartGramSelection
public import SymPlGH.Paper.Section15PiecesChartStepDiag
public import SymPlGH.Paper.Section15PiecesChartDomainProjPoints
public import SymPlGH.Paper.Section15PiecesPtrLeftCell

/-!
# The one-letter Gram identity from the signed chart

The locations of the numbered summands imply balance on each active pair.
The signed chart gives the dimension and scalar diagonal there. The two
partial traces give surjectivity, so commutation with the domain projection
determines the full cut Gram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CutUnder" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AtPt" => CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R

/-- At each nonzero cut piece every numbered summand has a location. -/
def ChartGramPoints (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
    ∀ i : Cs.X centreSortJ, ∃ g : (shoreFamily M).Tup bundleSort, AtPt e i g

/-- The signed reading is required only at pairs where the cut chart is active. -/
def ChartGramSigned (O : OuterOpening (shoreFamily M)) (r : ℂ) : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
    ∃ ω : CutSignedCoords (Kc e), ∀ i j : Cs.X centreSortJ,
      (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
      ChartPairSigned M xfer roots conj keep positive d lxfer hpc hper R x e ω i j r

/-- At an active pair the whole Gram commutes with the orthogonal domain projection. -/
def ChartGramComm (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
      (Pm e i j * Pm e i j = Pm e i j ∧ (Pm e i j)ᴴ = Pm e i j) →
      Gr x * Pm e i j = Pm e i j * Gr x

/-- The one-letter Gram law follows from the signed reading and the two closures. -/
theorem chart_gram_letters_of_signed (O : OuterOpening (shoreFamily M)) {r : ℂ}
    (hL : ∀ x : Cs.X pieceSort, ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x)))
    (hRw : ∀ x : Cs.X pieceSort, ptrL (CP * GG x * (CP)ᴴ) = r • leftMulR (frobRegAlg R) (RE (GG x)))
    (hpt : ChartGramPoints M xfer roots conj keep positive d lxfer hpc R O)
    (hsig : ChartGramSigned M xfer roots conj keep positive d lxfer hpc hper R O r)
    (hcom : ChartGramComm M xfer roots conj keep positive d lxfer hpc R O) :
    ChartGramLetters M xfer roots conj keep positive d lxfer hpc R O := by
  intro x e he hne
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e :=
    ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hp := hpt x e he hne
  have hpass := zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc he.1
  have hbal : ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
      ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j := by
    intro i j ha
    obtain ⟨g, hi⟩ := hp i
    obtain ⟨g', hj⟩ := hp j
    obtain rfl := cutSummand_points_eq_of_active M xfer roots conj keep positive d lxfer hpc R hc hpass i j hi hj ha
    exact zeroAlgPairCut_contained_of_point M xfer roots conj keep positive d lxfer hpc R hc hpass i j hi hj
  obtain ⟨ω, hsigned⟩ := hsig x e he hne
  obtain ⟨i, j, hd, hs, ha⟩ := pieceChart_active_of_signed M xfer roots conj keep positive d lxfer hpc hper R
    x hc he.1 hne ω hbal hsigned
  have hproj := chart_domain_proj_points M xfer roots conj keep positive d lxfer hpc R hc he.1 hp i j
  obtain ⟨-, -, hon, -⟩ := pieceChartN_bijOn_of_active M xfer roots conj keep positive d lxfer hpc R x hc he.1
    i j (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1
    (hL x) (hRw x) he.2.2.2.1 hd hs ha
  exact ⟨i, j, chart_step_single_of_comm M xfer roots conj keep positive d lxfer hpc R x hc he.1 i j
    hproj hs ha hon (hcom x e he hne i j ha hproj)⟩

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

/-- At a cell both closures have the required coefficient, the residual dimension. -/
theorem chart_gram_letters_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
      Yc.d.conjMirror hpc)).Coords} {k : ℕ} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))
    (hpt : ChartGramPoints Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R O)
    (hsig : ChartGramSigned Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc hper R O (Yc.hostDB : ℂ))
    (hcom : ChartGramComm Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R O) :
    ChartGramLetters Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R O :=
  chart_gram_letters_of_signed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc hper R O (SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd L a hpc R)
    (SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd L a hpc R) hpt hsig hcom

end Cell

end SymPlGH.Paper.Section15Steps
