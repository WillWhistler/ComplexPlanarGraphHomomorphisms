module

public import SymPlGH.Paper.Section15PiecesChartGramWordCore
public import SymPlGH.Paper.Section15PiecesChartSingleProd
public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Paper.Section15PiecesChartSignedSummand

/-!
# Passing a chart operator through the product of two singleton words

The left and right coefficient identities each determine an equality
on the entire two-letter word before the end cut.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "wP" => chartPairLift M xfer roots conj keep positive d hpc k Z₀ Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₀" => frobRefPass R (bundleJointCarrier lxfer Wc Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ML" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((ML).choose_spec.choose * (ML).chooseᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Op" => liftChartProduct (frobRegAlg R) Q₀ μ₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "μw" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL2" => liftL M xfer roots conj keep positive d hpc k [Z₀, Z₀]

set_option quotPrecheck false in
set_option hygiene false in
local notation "I₁" => (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z₀])
  (liftL M xfer roots conj keep positive d hpc k [Z₀]) ℂ)

/-- The word product with the empty tails of its singleton factors erased. -/
theorem chart_gram_word_product (k : ℕ) :
    μw = (chartGramWordMul (Fin k) μ₀).submatrix wL wP := by
  ext ⟨i,g,⟨⟩⟩ ⟨n,a,b,⟨⟩⟩
  rw [Matrix.kroneckerMap_apply, zeroPairMulWord, prodWord_apply]
  rfl

variable (G : Matrix (Fin k × (Z₀).L) (Fin k × (Z₀).L) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gw" => G.submatrix wL wL

/-- An operator commuting with left multiplication acts on the second
singleton word of the product. -/
theorem chart_gram_word_left (hl : ∀ a b, G *ᵥ Op a b = Op a (G *ᵥ b)) :
    Gw * μw = μw * (@id (Matrix LL2 LL2 ℂ) (WP I₁ Gw)) := by
  have hh := chart_gram_word_left_core (frobRegAlg R) Q₀ μ₀ G hl
  rw [chartSingle_prod_left M xfer roots conj keep positive d lxfer hpc R Z₀ Z₀ Z₀ G,
    chart_gram_word_product M xfer roots conj keep positive d hpc k]
  exact (Matrix.submatrix_mul_equiv G (chartGramWordMul (Fin k) μ₀) wL wL wP).trans
    ((congrArg (fun T => T.submatrix wL wP) hh).trans (Matrix.submatrix_mul_equiv (chartGramWordMul (Fin k) μ₀) _ wL wP wP).symm)

/-- An operator commuting with right multiplication acts on the first
singleton word of the product. -/
theorem chart_gram_word_right (hr : ∀ a b, G *ᵥ Op a b = Op (G *ᵥ a) b) :
    Gw * μw = μw * (@id (Matrix LL2 LL2 ℂ) (WP Gw I₁)) := by
  have hh := chart_gram_word_right_core (frobRegAlg R) Q₀ μ₀ (frobRegAlg_mul_unit R)
    (frobRefPass_unit R (bundleJointCarrier lxfer Wc Z₀)) G hr
  rw [chartSingle_prod_right M xfer roots conj keep positive d lxfer hpc R Z₀ Z₀ Z₀ G,
    chart_gram_word_product M xfer roots conj keep positive d hpc k]
  exact (Matrix.submatrix_mul_equiv G (chartGramWordMul (Fin k) μ₀) wL wL wP).trans
    ((congrArg (fun T => T.submatrix wL wP) hh).trans (Matrix.submatrix_mul_equiv (chartGramWordMul (Fin k) μ₀) _ wL wP wP).symm)

end SymPlGH.Paper.Section15Steps
