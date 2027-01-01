module

public import SymPlGH.Paper.Section15PiecesChartGramBimodule
public import SymPlGH.Paper.Section15PiecesChartStarIsometry
public import SymPlGH.Paper.Section15PiecesChartRegStarIso
public import SymPlGH.Paper.Section15PiecesChartPairStarUnitary
public import SymPlGH.Paper.Section15PiecesChartGramWordCut
public import SymPlGH.Paper.Section15PiecesChartGramWord

/-!
# Both module identities for the whole Gram of a piece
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

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

private theorem chart_frob_cinv {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)
    {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) :
    (frobRefPass R V).cinvᴴ * (frobRefPass R V).cinv = 1 := by
  change (R.carrierPass V)ᴴᴴ * (R.carrierPass V)ᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact (R.carrierPass_unitary V).2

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
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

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
local notation "WPl" => (@id (Matrix LL2 LL2 ℂ) (WP (Lw) Gcut))

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPr" => (@id (Matrix LL2 LL2 ℂ) (WP Gcut (Lw)))

local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "I₁" => (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z₀])
  (liftL M xfer roots conj keep positive d hpc k [Z₀]) ℂ)
local notation "μw" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)

variable (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gw" => (Gr).submatrix wL wL


set_option quotPrecheck false in
set_option hygiene false in
local notation "PL" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "VB" => bundleJointCarrier lxfer Wc Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₀" => frobRefPass R (VB)


set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((PL).choose_spec.choose * (PL).chooseᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Op" => liftChartProduct (frobRegAlg R) Q₀ μ₀

set_option maxHeartbeats 380000 in
theorem chart_pair_lift_star_iso (A : Matrix (Z₀).L (Z₀).L ℂ) (hA : Aᴴ * A = 1) :
    ∀ a b, star (liftChartStar (frobRegAlg R) Q₀ A a) ⬝ᵥ
       liftChartStar (frobRegAlg R) Q₀ A b = star b ⬝ᵥ a := by
  exact chart_star_isometry (frobRegAlg R) (Q₀) A (chart_frob_reg_star_iso R) (chart_frob_cinv R (VB)) hA

set_option maxHeartbeats 420000 in
theorem chart_gram_product_both :
    (∀ a b, Gr *ᵥ Op a b = Op a (Gr *ᵥ b)) ∧
    (∀ a b, Gr *ᵥ Op a b = Op (Gr *ᵥ a) b) := by
  obtain ⟨A, hL, hA⟩ := chart_pair_star_unitary M xfer roots conj keep positive d hpc lxfer
  exact chart_piece_gram_bimodule M xfer roots conj keep positive d lxfer hpc R x
    (PL).choose_spec.choose_spec.1 (PL).choose_spec.choose_spec.2 A hL
    (chart_pair_lift_star_iso M xfer roots conj keep positive d lxfer hpc R A hA)

end SymPlGH.Paper.Section15Steps

