module

public import SymPlGH.Paper.Section15PiecesChartRegularPairCoefficients

/-!
# Signed product at the chosen pair lift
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

namespace ChartRegularPair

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable {e : Fin k → ℂ} (ω : CutSignedCoords (CL e))
  (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List LO, Rt W e = Lf W e)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => zeroAlgU M xfer roots conj keep positive d hpc

local notation "J₀" => joinWord M xfer roots conj keep positive d hpc
local notation "Aₘ" => scalarLegWord M xfer roots conj keep positive d hpc

set_option maxHeartbeats 600000 in
include he hc hC in
/-- The product on the chosen pair lift is the first-opposite tensor
product through the adjoint of the signed cut identification. -/
theorem chart_regular_pair_choice (hs : regAlgStar (frobRegAlg R) e = e) :
    SignedLaw ω (BA) (Z₀)
      (image ω (prodWord M xfer roots conj keep positive d hpc (Z₀)
        (chartProductLift_exists M xfer roots conj keep positive d hpc).choose
        (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose))
      (ω.ω [Z₀] [BA,BA] (pairIdent M xfer roots conj keep positive d lxfer hpc R (BA) W₀ e))ᴴ
      ((zeroAlgScale M d)⁻¹ • image ω (zeroMulWord M xfer roots conj keep positive d hpc)) := by
  have hu := zeroAlgU_spec M xfer roots conj keep positive d hpc
  have hi := pairIdent_mem M xfer roots conj keep positive d lxfer hpc hper R (BA) hu e
  have hje : image ω J₀ = (ω.ω [Z₀] [BA,BA]
      (pairIdent M xfer roots conj keep positive d lxfer hpc R (BA) W₀ e))ᴴ := by
    erw [← ω.adj _ hi, pairIdent_conjTranspose M xfer roots conj keep positive d lxfer hpc R (BA) hs]
    unfold image cutOneKron joinWord
    rw [wordLeft_one_kron_comm]
  have hme : image ω Aₘ = (zeroAlgScale M d)⁻¹ • image ω (zeroMulWord M xfer roots conj keep positive d hpc) := by
    unfold image cutOneKron scalarLegWord
    rw [Matrix.kronecker_smul, Matrix.mul_smul, map_smul]
  have h := chart_regular_pair_signed M xfer roots conj keep positive d lxfer hpc hper R ω he hc hC
    (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.1
    (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.2
  rw [hje, hme] at h
  exact h

end SymPlGH.Paper.Section15Steps.ChartRegularPair
