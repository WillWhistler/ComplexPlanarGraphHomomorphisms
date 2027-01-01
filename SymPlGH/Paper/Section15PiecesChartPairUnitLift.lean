module

public import SymPlGH.Paper.Section15PiecesChartPairUnitBase

/-!
# Norm of the unit lifted to the bundle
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



set_option linter.unusedSectionVars false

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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UB" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ULC" => unitLiftCol (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "η₀" => pairsUnit₀ d true (Z₀).X.incl

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀" => ((loopScale d true : ℝ) : ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bu" => bundleUnitVec M xfer roots conj keep positive d hpc Z₀

set_option maxHeartbeats 600000 in
/-- On the lifted pair, the squared norm of the normalized unit is
the dimension. This fixes the adjoint of the right regular action. -/
theorem chart_pair_unit_norm_lift (lxfer : LocalToFine D period M.X hl hr)
    {fl : Matrix (Z₀).L (UB).L ℂ} (hfl : IsLiftOf (UB).base (Z₀).base η₀ fl) :
    ((s₀ • Bu fl)ᴴ * (s₀ • Bu fl)) () () = (Fintype.card (Z₀).L : ℂ) := by
  have hsm : Bu (s₀ • fl) = s₀ • Bu fl := by
    ext x u
    simp only [bundleUnitVec, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul,
      Matrix.smul_mulVec, Pi.smul_apply]
  have hg := bundleUnitVec_gram M xfer roots conj keep positive d hpc (Z₀) (hfl.smul' M s₀)
  have hcard : Fintype.card (Z₀).L =
      Fintype.card ((shoreFamily M).Tup bundleSort) * Fintype.card (Z₀).X.Xo := card_placeLift_eq hpc (Z₀).base
  rw [← hsm, hg, chart_pair_unit_norm_base, hcard, Nat.cast_mul]
  by_cases hA : Nonempty (Z₀).X.Xo
  · have hB : Nonempty (BA).X.Xo := ⟨hA.some.1⟩
    rw [unitLiftCol_norm M xfer roots conj keep positive d hpc lxfer
      (centre_nonempty M xfer roots conj keep positive d hpc hB), mul_comm]
  · rw [not_nonempty_iff] at hA
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, mul_zero]

end SymPlGH.Paper.Section15Steps

