module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs

/-!
# Expansion of the chart of a string on the numbering unit

In the recursive formula for a nonempty string, only the chart of the
first letter depends on the vector. This gives a linear map whose values
on the unit vectors determine its value on any pure tensor with the unit.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "UW" => unitVecW M xfer roots conj keep positive d lxfer hpc R

private def chartStringLinear (xs : List (Cs.X pieceSort)) :
    (Fin k × (Wd) xs.length → ℂ) →ₗ[ℂ]
      Matrix (Fin k × strType q (doubledWord xs.length)) (Fin k × strType q (doubledWord xs.length)) ℂ where
  toFun := SC xs
  map_add' a b := by
    cases xs with
    | nil =>
      ext i j
      simp only [stringChartCore, Matrix.kroneckerMap_apply, leftMulR, Matrix.of_apply,
        Pi.add_apply, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    | cons x xs =>
      have h (l : (Z₀).L) (w : (Wd) xs.length) :
          LC x (fun i => (a + b) (i, l, w)) l =
            LC x (fun i => a (i, l, w)) l + LC x (fun i => b (i, l, w)) l := by
        unfold letterChart
        rw [← map_add]
        congr 1
        funext p
        simp only [Pi.add_apply]
        split <;> simp
      simp only [stringChartCore, h, Matrix.add_kronecker, Matrix.add_mul,
        Finset.sum_add_distrib, submatrix_add_apply']
  map_smul' c a := by
    cases xs with
    | nil =>
      ext i j
      simp only [stringChartCore, Matrix.kroneckerMap_apply, leftMulR, Matrix.of_apply,
        Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    | cons x xs =>
      have h (l : (Z₀).L) (w : (Wd) xs.length) :
          LC x (fun i => (c • a) (i, l, w)) l = c • LC x (fun i => a (i, l, w)) l := by
        unfold letterChart
        rw [← map_smul]
        congr 1
        funext p
        simp only [Pi.smul_apply]
        split <;> simp
      simp only [stringChartCore, h, Matrix.smul_kronecker, Matrix.smul_mul,
        ← Finset.smul_sum, RingHom.id_apply, submatrix_smul_apply']

/-- Evaluate the chart on the numbering unit tensored with a word vector
by expanding the word vector in its coordinates. -/
theorem chart_string_unit_expand (xs : List (Cs.X pieceSort)) (v : (Wd) xs.length → ℂ) :
    (∑ w, v w • SC xs (UW (zeroWord M xfer roots conj keep positive d hpc xs.length) w)) =
      SC xs (chartPure (frobRegAlg R).unit v) := by
  let F := chartStringLinear M xfer roots conj keep positive d lxfer hpc R xs
  let U := zeroWord M xfer roots conj keep positive d hpc xs.length
  have h : (∑ w, v w • UW U w) = chartPure (frobRegAlg R).unit v := by
    funext p
    simp [unitVecW, chartPure, Finset.sum_apply, mul_ite, mul_comm]
  change (∑ w, v w • F (UW U w)) = F (chartPure (frobRegAlg R).unit v)
  rw [← h, map_sum]
  simp only [map_smul]

end SymPlGH.Paper.Section15Steps
