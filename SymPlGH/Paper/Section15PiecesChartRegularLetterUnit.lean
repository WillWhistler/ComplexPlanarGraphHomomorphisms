module

public import SymPlGH.Paper.Section15PiecesChartStringUnitProof
public import SymPlGH.Paper.Section15PiecesChartRegularUnitCore
public import SymPlGH.Paper.Section15PiecesChartActionMul
public import SymPlGH.Paper.Section15PiecesChartUnitLaws

/-!
# The chosen lifted unit in the physical chart

The right unit of the regular action acts on the right of each chart slice
as the identity. Since the span of these slices contains the identity, its
image in the physical chart is the identity as well.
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

private theorem chart_unit_from_regular {L Y : Type} [Fintype L] [DecidableEq L]
    [Fintype Y] [DecidableEq Y] (B : L → Matrix Y Y ℂ) (μ : Matrix L (L × L) ℂ) (u v : L → ℂ)
    (hm : ∀ i j, B i * B j = ∑ a, μ a (i, j) • B a)
    (hu : ∀ i, placeSlice μ i *ᵥ u = Pi.single i 1)
    (hv : ∑ i, v i • B i = 1) : ∑ i, u i • B i = 1 := by
  have h (i : L) : B i * (∑ j, u j • B j) = B i := by
    rw [Finset.mul_sum]
    simp only [Matrix.mul_smul, hm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have he (a : L) : ∑ j, u j * μ a (i,j) = (Pi.single i (1 : ℂ) : L → ℂ) a := by
      rw [← hu]
      simp only [placeSlice, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp [← Finset.sum_smul, he, Pi.single_apply, ite_smul]
  calc
    _ = (∑ i, v i • B i) * (∑ j, u j • B j) := by rw [hv, Matrix.one_mul]
    _ = 1 := by rw [Finset.sum_mul]; simp only [Matrix.smul_mul, h, hv]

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)
set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

include lxfer hfl in
/-- The chosen unit acts as the identity in the physical single-letter chart. -/
theorem chart_physical_slices_unit :
    ∑ y, bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y () • B₀ y = 1 := by
  obtain ⟨U, ml, hU, hml, hm⟩ := chartSlices_mul_exists M xfer roots conj keep positive d lxfer hpc
  obtain ⟨v, hv, _⟩ := chartWord_unit_exists M xfer roots conj keep positive d hpc
  exact chart_unit_from_regular B₀ (ml * Uᴴ) (uF) v hm
    (chart_regular_letter_unit M xfer roots conj keep positive d hpc hU hml hfl) hv

include hfl in
/-- The explicit lift of the unit acts as the identity for a string of pieces at any cut. -/
theorem chart_physical_letter_unit (e : Fin k → ℂ) (xs : List (Cs.X pieceSort)) :
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs
        (chartPure (frobRegAlg R).unit (Su (uF) xs.length)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length))
        (strType q (doubledWord xs.length)) ℂ)) * Ps xs := by
  have hu := chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc hfl
  have hv := chartWord_unit_pass M xfer roots conj keep positive d hpc (uF)
    ((bundleUnit_passes M xfer roots conj keep positive d hpc lxfer Z₀ Z₀
      (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl).2.1 [false, true])
  have h := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs
  rw [pieceStringChart, chart_string_unit_core M xfer roots conj keep positive d lxfer hpc R (uF) hu hv,
    Matrix.mul_assoc _ (Ps xs) (Ps xs), h, Matrix.mul_assoc, h]

end SymPlGH.Paper.Section15Steps
