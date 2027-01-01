module

public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Paper.Section15PiecesChartSignedPoint

/-!
# The column of a chart product of points of the calculus

At the family of Lemma 15.67(a), at a cut `e`, for a point `a` of the calculus (its column a map of the lifts from the
unit, cut by `e`) and any coefficient `b`, the column of the numbered product `a b` of the chart (Lemma 15.71) is the
product of `𝖠₀` after the product over `𝒩` of the two columns.

* `chartCoeffCol_liftChartProduct`: **`col(a b) = (1 ⊗ m̲)(col a ⊗_𝒩 col b)`** for a point `a`, with the canonical
  product `m̲ = zeroPairMulWord` of `𝖠₀`.

Paper: Lemma 15.71 (Step 8); Lemma 15.72(ii) (the algebra of a cut piece in the signed coordinates at `e`).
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
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

/-- **The column of a chart product of a point**: for a point `a` of the calculus at `e` and any coefficient `b`,
`col(a b) = (1_𝒩 ⊗ m̲)(col a ⊗_𝒩 col b)`, the numbered product taken with the canonical product `m^♮ U^*` of `𝖠₀`. -/
theorem chartCoeffCol_liftChartProduct {a : Fin k × (Z₀).L → ℂ}
    (ha : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (b : Fin k × (Z₀).L → ℂ) :
    chartCoeffCol M xfer roots conj keep positive d lxfer hpc R
        (liftChartProduct (frobRegAlg R)
          (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀)))
          (bundleProductMap M xfer roots conj keep positive d hpc (Z₀)
            (chartProductLift_exists M xfer roots conj keep positive d hpc).choose
            (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose) a b) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc) *
        colProd M xfer roots conj keep positive d lxfer hpc R (Z₀) a b :=
  vecColB_liftChartProduct M xfer roots conj keep positive d lxfer hpc R (Z₀) _ _ a b
    (point_right_eq_left M xfer roots conj keep positive d lxfer hpc R (Z₀) a
      (cutLiftCalc_map_comm_wordRight M xfer roots conj keep positive d lxfer hpc R hper ha))

end SymPlGH.Paper.Section15Steps
