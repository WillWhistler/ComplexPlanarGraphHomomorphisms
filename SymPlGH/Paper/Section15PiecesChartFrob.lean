module

public import SymPlGH.Paper.Section15PiecesChartProductLift
public import SymPlGH.Paper.Section15BundlesWithProductsLaws
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma

/-!
# The scaled Frobenius code of the chart object

Given the special dagger Frobenius laws on the compressed pair object,
lift its multiplication and unit with reciprocal scalings. This uses the
chosen lifts of the unscaled maps and keeps the original lifted carrier.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZPair" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

open SymPlGH.Evaluation.Odd.Codes (FrobCode)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

private theorem chartLift_unit_smul (fl : Matrix (ZPair).L (ZUnit).L ℂ) (s : ℂ) :
    bundleUnitVec M xfer roots conj keep positive d hpc (ZPair) (s • fl) =
      s • bundleUnitVec M xfer roots conj keep positive d hpc (ZPair) fl := by
  ext x u
  simp only [bundleUnitVec, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul,
    Matrix.smul_mulVec, Pi.smul_apply]

variable {U : Matrix ((ZPair).L × (ZPair).L) ((ZPair).juxt (ZPair)).L ℂ}
  {ml : Matrix (ZPair).L ((ZPair).juxt (ZPair)).L ℂ}
  {fl : Matrix (ZPair).L (ZUnit).L ℂ}
  (hU : IsProductLift (ZPair).base (ZPair).base ((ZPair).juxt (ZPair)).base
    (1 : Matrix ((ZPair).X.Xo × (ZPair).X.Xo) ((ZPair).X.Xo × (ZPair).X.Xo) ℂ) U)
  (hml : IsLiftOf ((ZPair).juxt (ZPair)).base (ZPair).base (pairsMul₀ d true (ZPair).X.incl) ml)
  (hfl : IsLiftOf (ZUnit).base (ZPair).base (pairsUnit₀ d true (ZPair).X.incl) fl)
  (s : ℂ)
  (hlaws : SpecialDaggerFrobeniusMatrix (s⁻¹ • pairsMul₀ d true (ZPair).X.incl)
    (s • pairsUnit₀ d true (ZPair).X.incl) 1)

/-- The code of the chart algebra on the entire lift of the grade-zero pair. -/
def chartLiftCode : FrobCode where
  H := (ZPair).L
  P := 1
  m := s⁻¹ • (ml * Uᴴ)
  η := s • bundleUnitVec M xfer roots conj keep positive d hpc (ZPair) fl
  idem := Matrix.mul_one 1
  adj := Matrix.conjTranspose_one
  supp := by
    have h := bundleProduct_supportedUnital M xfer roots conj keep positive d hpc (ZPair) hU
      (hml.smul' M s⁻¹) (hfl.smul' M s) hlaws
    rw [bundleProductMap, Matrix.smul_mul, chartLift_unit_smul] at h
    exact h
  frob := by
    have h := bundleProduct_specialDaggerFrobenius M xfer roots conj keep positive d hpc (ZPair) hU
      (hml.smul' M s⁻¹) (hfl.smul' M s) hlaws
    rw [bundleProductMap, Matrix.smul_mul, chartLift_unit_smul] at h
    exact h

theorem chartLiftCode_m :
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl s hlaws).m =
      s⁻¹ • (ml * Uᴴ) := rfl

theorem chartLiftCode_unit :
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl s hlaws).η =
      s • bundleUnitVec M xfer roots conj keep positive d hpc (ZPair) fl := rfl

end SymPlGH.Paper.Section15Steps
