module

public import SymPlGH.Paper.Section15PiecesChartPairSigned
public import SymPlGH.Paper.Section15PiecesChartSummandPhysical
public import SymPlGH.Paper.Section15PiecesChartGramCutBoth
public import SymPlGH.Paper.Section15PiecesChartGramDomainHerm
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartGramLetters

/-!
# The signed reading of the domain at the active pairs of a numbered cut (Lemma 15.72, Step 8 and (ii))

At the family of Lemma 15.67(a) with one numbering adjoined, at a cut `e` in the set `𝒞` of the numbered cuts: the
chart Gram commutes with the projection of the domain at every pair `(i, j)` of numbered summands
(`chart_summand_gram_physical`), the projection is self-adjoint (`chart_gram_domain_herm`), and the cut Gram passes the
cut product of `𝖠₀` on either leg (`chart_gram_cut_both`); with the core inputs `CutSignedPairCore` the domain is read
on the product of the two summands.

* `chartPairSigned_of_numbered`: **the signed reading of the domain at `(i, j)` (`ChartPairSigned`) from
  `CutSignedPairCore`** at a numbered cut;
* `chartGramSigned_of_pairCores`: **the signed reading at the active pairs of every nonzero cut piece
  (`ChartGramSigned`)**, from signed coordinates at each such cut and the core inputs at its active pairs.

Paper: Lemma 15.72 (Step 8, (15.chartgram): the chart Gram commutes with the two actions of the product of the
summands; in the coordinates it is a bimodule map of a graded-simple algebra, hence a scalar); Lemma 15.72(ii), (iii).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qcut" => (Pcut).submatrix wL wL

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gcut" => (L₀ e * Gr).submatrix wL wL

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e

set_option quotPrecheck false in
set_option hygiene false in
local notation "μe" => wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL2" => liftL M xfer roots conj keep positive d hpc k [Z₀, Z₀]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPl" => @id (Matrix LL2 LL2 ℂ) (WP (Lw) Gcut)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPr" => @id (Matrix LL2 LL2 ℂ) (WP Gcut (Lw))

set_option quotPrecheck false in
set_option hygiene false in
local notation "spl" => @id (K.S [Z₀, Z₀] ≃ K.S [Z₀] × K.S [Z₀]) (K.split [Z₀] [Z₀])

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LF" => liftFrame M xfer roots conj keep positive d lxfer hpc R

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

include hper in
/-- **The signed reading of the domain at a pair of numbered summands at a numbered cut** (Lemma 15.72, Step 8 and
(ii), (iii)): at a central projection `e` of `𝒩` in the set `𝒞` of the numbered cuts, from the core inputs
`CutSignedPairCore` at `K` with `r > 0`, the domain at `(i, j)` is read on `B_j ⊗ B_i^{sop}` through `J Σ`, an
isometry carrying the parity, on which the reading of the cut Gram commutes with both multiplications, of
dimension `r²`. -/
theorem chartPairSigned_of_numbered (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) (O : OuterOpening (shoreFamily M))
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (K : CutSignedCoords (Kc)) {r : ℕ} (hr : 0 < r)
    (I : CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r) :
    ChartPairSigned M xfer roots conj keep positive d lxfer hpc hper R x e K i j (r : ℂ) := by
  have h := chart_gram_cut_both M xfer roots conj keep positive d lxfer hpc hper R x O hc hC
  exact chartPairSigned_of_pairCore M xfer roots conj keep positive d lxfer hpc hper R x i j hc
    (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC) K hr I
    (chart_gram_domain_herm M xfer roots conj keep positive d lxfer hpc R O hc hC i j)
    (chart_summand_gram_physical M xfer roots conj keep positive d lxfer hpc R x e i j) h.1 h.2

include hper in
/-- **The signed reading at the active pairs of the nonzero cut pieces** (Lemma 15.72, Step 8 and (ii)): if at
every cut `e` under the left end projection of a piece with a nonzero cut there are signed coordinates `K` at `e`
with the core inputs `CutSignedPairCore` at `K` at each pair `(i, j)` where the cut chart is active, all of the
dimension `r > 0`, then the domain at each such pair has the signed reading with the scalar `r`
(`ChartGramSigned`). -/
theorem chartGramSigned_of_pairCores (O : OuterOpening (shoreFamily M)) {r : ℕ} (hr : 0 < r)
    (hcore : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∃ K : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e),
        ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
          Nonempty (CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r)) :
    ChartGramSigned M xfer roots conj keep positive d lxfer hpc hper R O (r : ℂ) := by
  intro x e he hne
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  obtain ⟨K, hK⟩ := hcore x e he hne
  exact ⟨K, fun i j ha => (hK i j ha).elim fun I =>
    chartPairSigned_of_numbered M xfer roots conj keep positive d lxfer hpc hper R x i j O hc he.1 K hr I⟩

end SymPlGH.Paper.Section15Steps
