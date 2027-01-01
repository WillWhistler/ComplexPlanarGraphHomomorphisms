module

public import SymPlGH.Paper.Section15PiecesChartActionMul
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15StepsBundlesProductCross

/-!
# Multiplication and passage on a single chart letter

The same lift of multiplication acts on the chart slices and commutes
with passing two copies of the bundle through a doubled wire.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

/-- Express naturality of a product map in passage blocks. -/
theorem chartWord_mul_blocks {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
    (P : Matrix (Y × H) (H × Y) ℂ) (μ : Matrix H (H × H) ℂ)
    (hp : P * (μ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ μ) * successivePass P P)
    (t b u : H) :
    ∑ w₁, ∑ u₁, μ t (w₁, u₁) • (passageBlock P w₁ b * passageBlock P u₁ u) =
      ∑ s, μ s (b, u) • passageBlock P t s := by
  rw [(natural_iff_blocks P (successivePass P P) μ).1 hp t (b, u), Fintype.sum_prod_type]
  simp only [passageBlock_successivePass]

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
local notation "P₀" => bundlePassB M xfer roots conj keep positive d (Z₀) [false, true]

set_option maxHeartbeats 640000 in
include lxfer in
/-- The lifted multiplication commutes with the doubled-wire passage. -/
theorem chartWord_mul_pass
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml) :
    P₀ * ((ml * Uᴴ) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ (ml * Uᴴ)) *
        successivePass P₀ P₀ :=
  bundlePass_productMap M xfer roots conj keep positive d hpc lxfer (Z₀) (Z₀) (Z₀) hU
    (chartProduct_F0 M xfer roots conj keep positive d hpc) ml hml [false, true]

set_option maxHeartbeats 640000 in
include lxfer in
/-- The multiplication satisfying both the slice law and the block law for word products. -/
theorem chartWord_mul_seed :
    ∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ,
      (∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j) ∧
      ∀ t b u, ∑ w₁, ∑ u₁, μ t (w₁, u₁) • (passageBlock P₀ w₁ b * passageBlock P₀ u₁ u) =
        ∑ s, μ s (b, u) • passageBlock P₀ t s := by
  obtain ⟨U, ml, hU, hml⟩ := chartProductLift_exists M xfer roots conj keep positive d hpc
  refine ⟨ml * Uᴴ, chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml, ?_⟩
  exact chartWord_mul_blocks P₀ (ml * Uᴴ)
    (chartWord_mul_pass M xfer roots conj keep positive d lxfer hpc hU hml)

end SymPlGH.Paper.Section15Steps
