module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Paper.Section15StepsBundlesProductPass

/-!
# The unscaled product on the lift of the chart object

The chart object is the juxtaposition of two grade-zero bundles. Compress
the product of pairs to that object and lift it by rule (L2). The
multiplication on two copies of the lifted space is then `ml * Uᴴ`.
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

/-- The compression of the product of pairs to the chart object is a map of `𝔉₀`. -/
theorem chartProduct_F0 :
    F0Map ((ZPair).juxt (ZPair)).X (ZPair).X (pairsMul₀ d true (ZPair).X.incl) := by
  have h := F0Map.of_raw xfer conj keep ((ZPair).juxt (ZPair)).X (ZPair).X (pairsMulJ_fineMap true)
  refine (congrArg _ ?_).mpr h
  exact (compress_pairsMulJ (b := true) (ZPair).X.incl).symm

/-- The identification of the product lift and a lift of the unscaled
multiplication, both on the same chart object. -/
theorem chartProductLift_exists :
    ∃ (U : Matrix ((ZPair).L × (ZPair).L) ((ZPair).juxt (ZPair)).L ℂ)
      (ml : Matrix (ZPair).L ((ZPair).juxt (ZPair)).L ℂ),
      IsProductLift (ZPair).base (ZPair).base ((ZPair).juxt (ZPair)).base
        (1 : Matrix ((ZPair).X.Xo × (ZPair).X.Xo) ((ZPair).X.Xo × (ZPair).X.Xo) ℂ) U ∧
      IsLiftOf ((ZPair).juxt (ZPair)).base (ZPair).base (pairsMul₀ d true (ZPair).X.incl) ml := by
  obtain ⟨U, hU⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d (ZPair) (ZPair)
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨ml, hml, _⟩ := (Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc
    ((ZPair).juxt (ZPair)).base (ZPair).base).1 _ (chartProduct_F0 M xfer roots conj keep positive d hpc)
  exact ⟨U, ml, hU, hml⟩

end SymPlGH.Paper.Section15Steps
