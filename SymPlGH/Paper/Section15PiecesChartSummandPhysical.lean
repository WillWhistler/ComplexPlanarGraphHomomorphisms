module

public import SymPlGH.Paper.Section15PiecesChartSummandPhysicalLegs
public import SymPlGH.Paper.Section15PiecesChartSummandGram
public import SymPlGH.Paper.Section15PiecesChartSummandDirectLegs
public import SymPlGH.Paper.Section15PiecesChartSummandRight
public import SymPlGH.Paper.Section15PiecesChartGramLetters
public import SymPlGH.Paper.Section15PiecesChartGramNaturality
public import SymPlGH.Paper.Section15PiecesChartDomainLaws
public import SymPlGH.Paper.Section15ChartDomainCalc

/-!
# The whole chart Gram commutes with the numbered domain projection

After splitting the pair bundle, the two summands act through the two
insertions of the centre. Both opened insertions are Hermitian and
commute with the piece projection. Closing the doubled wire therefore
preserves commutation with both summands. Naturality on the numbering
wire gives commutation with the end cut.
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
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc
local notation "JW" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true
local notation "ρ" => pieceAction M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
local notation "ρ₁" => actionThrough (K := (ZW).code) (K' := (JW).code)
  (centreJLift M xfer roots conj keep positive d hpc) (ρ)
set_option quotPrecheck false in
local notation "ρ₂" => actionThrough (K := (ZW).code) (K' := (JW).code)
  (centreRightLift M xfer roots conj keep positive d hpc) (ρ)


local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc
local notation "uu" => zeroAlgU M xfer roots conj keep positive d hpc
local notation "F₁" => chartDualFactor M xfer roots conj keep positive d hpc
local notation "F₂" => chartWireFactor M xfer roots conj keep positive d hpc
local notation "rr" => centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc
local notation "cc" => bundleCross M xfer roots conj keep positive d (ZB) (BA)
local notation "Bsl" => chartSliceArray (B₀)
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R (Z₀)
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R
local notation "A₀" => zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R
local notation "V₀" => zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R
local notation "s₀" => zeroAlgPairSplit M xfer roots conj keep positive d hpc
local notation "W₀" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uu)
set_option quotPrecheck false in
local notation "Iₕ" => (1 : Matrix (BA).L (BA).L ℂ)
local notation "Iᵧ" => (1 : Matrix DW DW ℂ)
set_option quotPrecheck false in
local notation "T₀" => chartActBeside (Fin k)
  (chartSliceArray (fun p : (BA).L × (BA).L => F₁ p.1 * F₂ p.2))

set_option maxHeartbeats 1500000 in
/-- Commutation follows from the actions on the two legs and the mixed exchange. -/
theorem chart_summand_gram_physical_of_legs
    (h₁ : ∀ (h : (ZB).L) (l : (BA).L), ∑ b, placeSlice (rr) h b l • F₁ b = placeSlice (ρ₁) h * F₁ l)
    (h₂ : ∀ (h : (ZB).L) (l : (BA).L), ∑ b, placeSlice (rr) h b l • F₂ b = placeSlice (ρ₂) h * F₂ l)
    (hm : ∀ (h : (ZB).L) (l : (BA).L),
      placeSlice (ρ₂) h * F₁ l = ∑ a, ∑ b, cc (b,a) (h,l) • (F₁ b * placeSlice (ρ₂) a))
    (x : Cs.X pieceSort) (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    Gr x * Pcut e i j = Pcut e i j * Gr x := by
  let X := ((A₀ i ⊗ₖ Iₕ).submatrix s₀ s₀)
  let Y := (V₀ j).submatrix s₀ s₀
  have hfact : Pcut e i j = L₀ e * ((W₀)ᴴ * (X * Y) * W₀) := by
    unfold X Y
    rw [Matrix.submatrix_mul_equiv]
    exact cut_conj_juxt (leftMulR (frobRegAlg R) e) (A₀ i) (V₀ j) (uu)
  have hL : L₀ e * Gr x = Gr x * L₀ e :=
    chartClosedGram_intertwine (Bsl) (leftMulR (frobRegAlg R) e) (G₀ x) (G₀ x)
      (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e)
  have hw : (W₀)ᴴ * W₀ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, (zeroAlgU_spec M xfer roots conj keep positive d hpc).1, Matrix.one_kronecker_one]
  have hT : chartActBeside (Fin k) (Bsl) * ((W₀)ᴴ ⊗ₖ Iᵧ) = T₀ :=
    chart_summand_direct (Fin k) (B₀) (F₁) (F₂) (uu)
      (chart_slices_direct M xfer roots conj keep positive d hpc)
  have hX : T₀ * (X ⊗ₖ Iᵧ) = R.openedProj centreSortJ (ρ₁) i * T₀ :=
    chart_summand_first (F₁) (F₂) (fun h => (R.z centreSortJ h i)ᴴ) (placeSlice (rr))
      (placeSlice (ρ₁)) h₁
  have hY : T₀ * (Y ⊗ₖ Iᵧ) = R.openedProj centreSortJ (ρ₂) j * T₀ := by
    let BA' := bundleJointCarrier lxfer (Wc) (BA)
    have ha : V₀ j = ∑ b, (∑ a, (R.z centreSortJ a j)ᴴ ⊗ₖ passageBlock (cc) b a) ⊗ₖ placeSlice (rr) b :=
      chart_summand_after R BA' centreSortJ (rr) j
    unfold Y
    rw [ha]
    exact chart_summand_second (F₁) (F₂) (fun h => (R.z centreSortJ h j)ᴴ) (placeSlice (rr))
      (placeSlice (ρ₂)) (cc) h₂ hm
  have hx : Xᴴ = X := by
    unfold X
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      zeroAlgSummand_herm]
  have hy : Yᴴ = Y := by
    unfold Y
    rw [Matrix.conjTranspose_submatrix, zeroAlgAfter_herm]
  have hJ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hc : Gr x * ((W₀)ᴴ * (X * Y) * W₀) = ((W₀)ᴴ * (X * Y) * W₀) * Gr x :=
    chart_summand_gram_split (Bsl) (G₀ x) (W₀) X Y (R.openedProj centreSortJ (ρ₁) i)
      (R.openedProj centreSortJ (ρ₂) j) (T₀) hw hT hX hY hx hy
      (chart_centre_first_herm M xfer roots conj keep positive d lxfer hpc R i)
      (chart_centre_second_herm M xfer roots conj keep positive d lxfer hpc R j)
      (partC_centre_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R i x)
      (partC_centre_right_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R j x)
  rw [hfact, ← Matrix.mul_assoc, ← hL, Matrix.mul_assoc, hc, Matrix.mul_assoc (L₀ e)]

/-- The uncut Gram commutes with every numbered pair projection and every end cut. -/
theorem chart_summand_gram_physical (x : Cs.X pieceSort) (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    Gr x * Pcut e i j = Pcut e i j * Gr x :=
  chart_summand_gram_physical_of_legs M xfer roots conj keep positive d lxfer hpc R
    (chart_leg_first M xfer roots conj keep positive d lxfer hpc)
    (chart_leg_second M xfer roots conj keep positive d lxfer hpc)
    (chart_leg_mixed M xfer roots conj keep positive d lxfer hpc) x e i j

/-- The commutation input of the one-letter Gram law holds on every opened chart. -/
theorem chart_gram_comm (O : OuterOpening (shoreFamily M)) :
    ChartGramComm M xfer roots conj keep positive d lxfer hpc R O := by
  intro x e _ _ i j _ _
  exact chart_summand_gram_physical M xfer roots conj keep positive d lxfer hpc R x e i j

end SymPlGH.Paper.Section15Steps
