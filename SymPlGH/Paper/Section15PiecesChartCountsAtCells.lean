module

public import SymPlGH.Paper.Section15PiecesChartSignedDiag
public import SymPlGH.Paper.Section15PiecesChartOnActiveRange
public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalanceAssembly
public import SymPlGH.Paper.Section15PiecesDual1572
public import SymPlGH.Paper.Section15ChartDomainCalc
public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalancePlace
public import SymPlGH.Paper.Section15PiecesChartPlaceAgree
public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15Lemma1572ClauseOne
public import SymPlGH.Paper.Section15Lemma1572ClauseOneLeft
public import SymPlGH.Paper.Section15PiecesMirror

/-!
# The counts of the chart of a cut piece from its signed coordinates, at the family and at the cells

At the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`, for a piece `Y` with the projection `G` and a
central projection `e` of `𝒩` in the numbered centre with `eG ≠ 0`: an active pair of numbered summands carries the
dimension `r² tr L_e` of Step 8 and the scalar Gram, given at every active pair the cut pair in the balanced part
and, in the signed coordinates of the cut calculus at `e`, an isometry of the two graded-simple signed factors onto
the image of the domain projection.

* `ChartPairBalanced`, `ChartPairSigned`: the inputs at a pair of numbered summands;
* `zeroAlgPass_leftMulR_of_inNumberedC`: the passage of `𝒩` through `𝔄̲` carries the left action of `e` across;
* `pieceChart_active_of_signed`, `pieceChart_counts_of_signed`: the active pair and the counts of Lemma 15.72(i);
* `chartDomain_finrank_of_parts`, `chartGram_scalar_of_parts`: the dimension and the Gram at one active pair;
* `pieceChart_active_of_parts`, `pieceChart_counts_of_parts`: the same, with every numbered summand cut by `e` at a point
  of `𝒪` and the signed data given part by part;
* `pieceChart_active_cell_of_signed`, `pieceChart_counts_cell_of_signed`: the same at a cell, `r` the residual
  dimension.

Paper: Lemma 15.71 (Step 8); Lemma 15.72(i), (v); Lemma 15.75.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Algebra.SuperStar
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

  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable (x : Cs.X pieceSort)
set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "P₀" => doubledPass M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "A₀" => liftChart (frobRegAlg R) P₀ (chartSlices M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Chₑ" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => chartDomain M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e
set_option quotPrecheck false in
set_option hygiene false in
local notation "Xc" => [Z₀]
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qcut" => (Pcut).submatrix wL wL
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gcut" => (L₀ e * Gr).submatrix wL wL
set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-- **The cut pair at two numbered summands lies in the balanced part** (Lemma 15.72, Step 8): the cut pair
`((L_e ⊗ 1) 𝔭_i ⊗ 1) · 𝔭_j^{after}`, read on `𝒩 ⊗ (𝔄̲ ⊗ 𝔄̲)`, is fixed by the balance `1 ⊗ U U^*`. -/
def ChartPairBalanced (e : Fin k → ℂ) (i j : Cs.X centreSortJ) : Prop :=
  (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
      (WU * (WU)ᴴ) =
    (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc)

/-- **The signed reading of the domain at two numbered summands** (Lemma 15.72, Step 8): a parity-preserving isometry
`J` from the tensor product of two graded-simple algebras with `r²` basis vectors in all onto the signed image of the
domain projection read on `[Z₀]`, with `Jᴴ ω((L_e ⊗ 1) Gr) J` commuting with both multiplications of the tensor product. -/
def ChartPairSigned (e : Fin k → ℂ) (ω : CutSignedCoords Kc) (i j : Cs.X centreSortJ) (r : ℂ) : Prop :=
  ∃ (B B' : FinSuperStarAlgebra) (J : Matrix (ω.S Xc) (Fin B.N × Fin B'.N) ℂ),
    B.GradedSimple ∧ B'.GradedSimple ∧ J * Jᴴ = ω.ω Xc Xc Qcut ∧ Jᴴ * J = 1 ∧
    parityOpS (ω.par Xc) * J = J * gParity B B' ∧
    (∀ a b, (Jᴴ * ω.ω Xc Xc Gcut * J) * gLeft B B' a b = gLeft B B' a b * (Jᴴ * ω.ω Xc Xc Gcut * J)) ∧
    (∀ a b, (Jᴴ * ω.ω Xc Xc Gcut * J) * gRight B B' a b = gRight B B' a b * (Jᴴ * ω.ω Xc Xc Gcut * J)) ∧
    (Fintype.card (Fin B.N × Fin B'.N) : ℂ) = r ^ 2

/-- **The passage of `𝒩` through `𝔄̲` carries the left action of a central `e` of `𝒞` across** (Lemma 15.72,
Step 8): the right action of `e` on the lift of `𝔄` is its left action. -/
theorem zeroAlgPass_leftMulR_of_inNumberedC (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e) :
    HMul.hMul (bundleObjectPass R (BA)) (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (BA).L (BA).L ℂ)) =
      HMul.hMul ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ leftMulR (frobRegAlg R) e) (bundleObjectPass R (BA)) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := inNumberedC_algebra M xfer roots conj keep positive d lxfer Wc R O
  have h1 := h e hC (BA)
  have h3 : HMul.hMul (HMul.hMul (bundleObjectPass R (BA))ᴴ
      ((1 : Matrix (BA).L (BA).L ℂ) ⊗ₖ rightMulR (frobRegAlg R) e)) (bundleObjectPass R (BA)) =
      leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (BA).L (BA).L ℂ) := by
    rw [← numberedRightAct_eq_passConj M xfer roots conj keep positive d lxfer hpc R]
    exact h1
  have hu : HMul.hMul (bundleObjectPass R (BA)) (bundleObjectPass R (BA))ᴴ = 1 :=
    (bundleObjectPass_unitary R (BA)).2
  rw [← h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, hc.1]

/-- **An active pair of numbered summands with the counts of Step 8** (Lemma 15.71, Step 8): for a central projection
`e` of `𝒩` in the numbered centre with `eG ≠ 0`, numbered summands `i`, `j` with the chart not vanishing on the domain
`𝖠` at `(i, j)`, the dimension `r² tr L_e` of `𝖠` and the Gram scalar on `𝖠`, given at every active pair the cut pair
in the balanced part and the signed reading of the domain. -/
theorem pieceChart_active_of_signed (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ ≠ 0) {r : ℂ} (ω : CutSignedCoords Kc)
    (hbal : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j)
    (hsig : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      ChartPairSigned M xfer roots conj keep positive d lxfer hpc hper R x e ω i j r) :
    ∃ i j : Cs.X centreSortJ,
      (Module.finrank ℂ D₀ : ℂ) = r ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e) ∧
      (∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a)) ∧
      ∃ a ∈ D₀, Chₑ e G₀ a ≠ 0 := by
  obtain ⟨i, j, ha⟩ := pieceChartDomain_active M xfer roots conj keep positive d lxfer hpc R x hc hC hne
  have hpass := zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC
  obtain ⟨hi, hh, -⟩ := chartDomainProj_proj_of_contained M xfer roots conj keep positive d lxfer hpc R hc hpass i j
    (hbal i j ha)
  have hQ := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  obtain ⟨B, B', J, hB, hB', hj, hiso, hp, hl', hr', hcard⟩ := hsig i j ha
  refine ⟨i, j, ?_, ?_, ha⟩
  · exact chartDomain_dim_of_signed M xfer roots conj keep positive d lxfer hpc hper R (e := e) i j
      ω hi hQ J hj hiso hcard
  · exact pieceChartGram₀_diag_of_signed M xfer roots conj keep positive d lxfer hpc hper R x hc i j
      ω hB hB' hi hh hQ J hj hiso hp hl' hr'

/-- **The counts of Lemma 15.72(i) from the signed coordinates** (Lemma 15.71, Step 8): an injective chart into the
algebra of the cut piece from a domain of dimension `r² tr L_e`, under the inputs of `pieceChart_active_of_signed`. -/
theorem pieceChart_counts_of_signed (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ ≠ 0) {r : ℂ} (ω : CutSignedCoords Kc)
    (hbal : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j)
    (hsig : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      ChartPairSigned M xfer roots conj keep positive d lxfer hpc hper R x e ω i j r) :
    ∃ (Dm : Type) (_ : AddCommGroup Dm) (_ : Module ℂ Dm) (_ : FiniteDimensional ℂ Dm)
      (f : Dm →ₗ[ℂ] Matrix (Fin k × DW) (Fin k × DW) ℂ),
      Function.Injective f ∧
      (∀ y, leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ * f y = f y ∧
        f y * leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ = f y ∧
        ∀ z, f y * numRight M xfer roots conj keep positive d lxfer hpc R z =
          numRight M xfer roots conj keep positive d lxfer hpc R z * f y) ∧
      (Module.finrank ℂ Dm : ℂ) = r ^ 2 * (leftMulR (frobRegAlg R) e).trace := by
  obtain ⟨i, j, hd, hs, ha⟩ := pieceChart_active_of_signed M xfer roots conj keep positive d lxfer hpc hper R x hc hC
    hne ω hbal hsig
  exact pieceChart_counts_of_active M xfer roots conj keep positive d lxfer hpc R x hc hC i j hs ha hd

/-- **An active pair of numbered summands with the counts of Step 8, from the parts** (Lemma 15.71, Step 8): as
`pieceChart_active_of_signed`, with every numbered summand, cut by `e`, at a point of `𝒪`, and the
signed reading of the domain given by two families `B`, `B'` of algebras and a family `J` of isometries, each law
at every active pair. -/
theorem pieceChart_active_of_parts (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ ≠ 0) {r : ℂ} (ω : CutSignedCoords Kc)
    (hpt : ∀ i : Cs.X centreSortJ,
      ∃ g₀ : (shoreFamily M).Tup bundleSort, CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (B B' : Cs.X centreSortJ → Cs.X centreSortJ → FinSuperStarAlgebra)
    (J : ∀ i j : Cs.X centreSortJ, Matrix (ω.S Xc) (Fin (B i j).N × Fin (B' i j).N) ℂ)
    (hB : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → (B i j).GradedSimple)
    (hB' : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → (B' i j).GradedSimple)
    (hj : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → J i j * (J i j)ᴴ = ω.ω Xc Xc Qcut)
    (hiso : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → (J i j)ᴴ * J i j = 1)
    (hp : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      parityOpS (ω.par Xc) * J i j = J i j * gParity (B i j) (B' i j))
    (hl' : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → ∀ a b,
      ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j) * gLeft (B i j) (B' i j) a b =
        gLeft (B i j) (B' i j) a b * ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j))
    (hr' : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → ∀ a b,
      ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j) * gRight (B i j) (B' i j) a b =
        gRight (B i j) (B' i j) a b * ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j))
    (hcard : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      (Fintype.card (Fin (B i j).N × Fin (B' i j).N) : ℂ) = r ^ 2) :
    ∃ i j : Cs.X centreSortJ,
      (Module.finrank ℂ D₀ : ℂ) = r ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e) ∧
      (∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a)) ∧
      ∃ a ∈ D₀, Chₑ e G₀ a ≠ 0 := by
  have hpass := zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC
  refine pieceChart_active_of_signed M xfer roots conj keep positive d lxfer hpc hper R x hc hC hne ω ?_ ?_
  · intro i j ha
    obtain ⟨g₀, hi⟩ := hpt i
    obtain ⟨g₁, hj'⟩ := hpt j
    obtain rfl := cutSummand_points_eq_of_active M xfer roots conj keep positive d lxfer hpc R hc hpass i j hi hj' ha
    exact zeroAlgPairCut_contained_of_point M xfer roots conj keep positive d lxfer hpc R hc hpass i j hi hj'
  · intro i j ha
    exact ⟨B i j, B' i j, J i j, hB i j ha, hB' i j ha, hj i j ha, hiso i j ha, hp i j ha, hl' i j ha, hr' i j ha,
      hcard i j ha⟩

/-- **The counts of Lemma 15.72(i) from the parts** (Lemma 15.71, Step 8): under the inputs of
`pieceChart_active_of_parts`. -/
theorem pieceChart_counts_of_parts (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ ≠ 0) {r : ℂ} (ω : CutSignedCoords Kc)
    (hpt : ∀ i : Cs.X centreSortJ,
      ∃ g₀ : (shoreFamily M).Tup bundleSort, CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (B B' : Cs.X centreSortJ → Cs.X centreSortJ → FinSuperStarAlgebra)
    (J : ∀ i j : Cs.X centreSortJ, Matrix (ω.S Xc) (Fin (B i j).N × Fin (B' i j).N) ℂ)
    (hB : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → (B i j).GradedSimple)
    (hB' : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → (B' i j).GradedSimple)
    (hj : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → J i j * (J i j)ᴴ = ω.ω Xc Xc Qcut)
    (hiso : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → (J i j)ᴴ * J i j = 1)
    (hp : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      parityOpS (ω.par Xc) * J i j = J i j * gParity (B i j) (B' i j))
    (hl' : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → ∀ a b,
      ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j) * gLeft (B i j) (B' i j) a b =
        gLeft (B i j) (B' i j) a b * ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j))
    (hr' : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) → ∀ a b,
      ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j) * gRight (B i j) (B' i j) a b =
        gRight (B i j) (B' i j) a b * ((J i j)ᴴ * ω.ω Xc Xc Gcut * J i j))
    (hcard : ∀ i j : Cs.X centreSortJ, (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0) →
      (Fintype.card (Fin (B i j).N × Fin (B' i j).N) : ℂ) = r ^ 2) :
    ∃ (Dm : Type) (_ : AddCommGroup Dm) (_ : Module ℂ Dm) (_ : FiniteDimensional ℂ Dm)
      (f : Dm →ₗ[ℂ] Matrix (Fin k × DW) (Fin k × DW) ℂ),
      Function.Injective f ∧
      (∀ y, leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ * f y = f y ∧
        f y * leftCut M xfer roots conj keep positive d lxfer hpc R e G₀ = f y ∧
        ∀ z, f y * numRight M xfer roots conj keep positive d lxfer hpc R z =
          numRight M xfer roots conj keep positive d lxfer hpc R z * f y) ∧
      (Module.finrank ℂ Dm : ℂ) = r ^ 2 * (leftMulR (frobRegAlg R) e).trace := by
  obtain ⟨i, j, hd, hs, ha⟩ := pieceChart_active_of_parts M xfer roots conj keep positive d lxfer hpc hper R x hc hC
    hne ω hpt B B' J hB hB' hj hiso hp hl' hr' hcard
  exact pieceChart_counts_of_active M xfer roots conj keep positive d lxfer hpc R x hc hC i j hs ha hd

/-- The domain projection at an active pair is an orthogonal projection, when every numbered summand, cut by `e`,
lies at a point of `𝒪` (Lemma 15.72, Step 8). -/
theorem chartDomainProj_proj_of_active_points (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hpt : ∀ i : Cs.X centreSortJ,
      ∃ g₀ : (shoreFamily M).Tup bundleSort, CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (i j : Cs.X centreSortJ) (ha : (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0)) :
    Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut := by
  have hpass := zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC
  obtain ⟨g₀, hi⟩ := hpt i
  obtain ⟨g₁, hj'⟩ := hpt j
  obtain rfl := cutSummand_points_eq_of_active M xfer roots conj keep positive d lxfer hpc R hc hpass i j hi hj' ha
  obtain ⟨h1, h2, -⟩ := chartDomainProj_proj_of_point M xfer roots conj keep positive d lxfer hpc R hc hpass i j hi hj'
  exact ⟨h1, h2⟩

/-- **The dimension of the domain of the chart at an active pair** (Lemma 15.71, Step 8): `r² tr L_e`, from the
signed reading of the domain by an isometry `J` from `r²` signed basis vectors. -/
theorem chartDomain_finrank_of_parts (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hpt : ∀ i : Cs.X centreSortJ,
      ∃ g₀ : (shoreFamily M).Tup bundleSort, CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (i j : Cs.X centreSortJ) (ha : (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0)) {r : ℂ} (ω : CutSignedCoords Kc)
    {B B' : FinSuperStarAlgebra} (J : Matrix (ω.S Xc) (Fin B.N × Fin B'.N) ℂ)
    (hj : J * Jᴴ = ω.ω Xc Xc Qcut) (hiso : Jᴴ * J = 1)
    (hcard : (Fintype.card (Fin B.N × Fin B'.N) : ℂ) = r ^ 2) :
    (Module.finrank ℂ D₀ : ℂ) = r ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e) := by
  obtain ⟨hi, -⟩ := chartDomainProj_proj_of_active_points M xfer roots conj keep positive d lxfer hpc R x hc hC hpt
    i j ha
  exact chartDomain_dim_of_signed M xfer roots conj keep positive d lxfer hpc hper R (e := e) i j ω hi
    (chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j) J hj hiso hcard

/-- **The Gram of the chart is a scalar on its domain at an active pair** (Lemma 15.71, (15.chartgram)), from the
signed reading of the domain by a parity-preserving isometry `J` from two graded-simple algebras, with
`Jᴴ ω((L_e ⊗ 1) Gr) J` commuting with both multiplications. -/
theorem chartGram_scalar_of_parts (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)} (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (hpt : ∀ i : Cs.X centreSortJ,
      ∃ g₀ : (shoreFamily M).Tup bundleSort, CutSummandAtPoint M xfer roots conj keep positive d lxfer hpc R e i g₀)
    (i j : Cs.X centreSortJ) (ha : (∃ a ∈ D₀, Chₑ e G₀ a ≠ 0)) (ω : CutSignedCoords Kc)
    {B B' : FinSuperStarAlgebra} (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    (J : Matrix (ω.S Xc) (Fin B.N × Fin B'.N) ℂ)
    (hj : J * Jᴴ = ω.ω Xc Xc Qcut) (hiso : Jᴴ * J = 1)
    (hp : parityOpS (ω.par Xc) * J = J * gParity B B')
    (hl' : ∀ a b, (Jᴴ * ω.ω Xc Xc Gcut * J) * gLeft B B' a b = gLeft B B' a b * (Jᴴ * ω.ω Xc Xc Gcut * J))
    (hr' : ∀ a b, (Jᴴ * ω.ω Xc Xc Gcut * J) * gRight B B' a b = gRight B B' a b * (Jᴴ * ω.ω Xc Xc Gcut * J)) :
    ∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a) := by
  obtain ⟨hi, hh⟩ := chartDomainProj_proj_of_active_points M xfer roots conj keep positive d lxfer hpc R x hc hC hpt
    i j ha
  exact pieceChartGram₀_diag_of_signed M xfer roots conj keep positive d lxfer hpc hper R x hc i j ω hB hB' hi hh
    (chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j) J hj hiso hp hl' hr'

end SymPlGH.Paper.Section15Steps
