module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs

/-!
# Lemma 15.75 · Expanding the chart after insertion

An inserted vector is a sum of pure tensors, one for each coordinate
of the original word. Its chart is the sum of the corresponding unit
actions weighted by left multiplication in the numbering algebra.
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

private theorem chart_expand_pure_insert {Λ H W Y : Type} [Fintype Λ] [DecidableEq Λ]
    [Fintype H] [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (B : H → Matrix Y Y ℂ) (G : H → ℂ) (D : H → W) (v : Λ × W → ℂ) :
    liftChart A P B (fun p => G p.2 * v (p.1, D p.2)) =
      ∑ w, (leftMulR A (fun i => v (i,w)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        liftChart A P B (fun p => G p.2 * (if D p.2 = w then A.unit p.1 else 0)) := by
  let b (w : W) (h : H) := if D h = w then G h else 0
  have hs : (fun p : Λ × H => G p.2 * v (p.1, D p.2)) =
      ∑ w, chartPure (fun i => v (i,w)) (b w) := by
    funext ⟨i,h⟩
    simp [chartPure, b, mul_comm]
  have hu (w : W) : (fun p : Λ × H => G p.2 * (if D p.2 = w then A.unit p.1 else 0)) =
      chartPure A.unit (b w) := by
    funext ⟨i,h⟩
    by_cases e : D h = w <;> simp [chartPure, b, e, mul_comm]
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hu, liftChart_pure A hA hmu P hL hU, liftChart_pure A hA hmu P hL hU,
    leftMulR_unit', Matrix.one_kronecker_one, Matrix.one_mul]

/-- The entries of a column of right multiplications are recovered by applying it to the unit. -/
theorem chart_insert_right_unit {Λ W : Type} [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
    (A : RegAlgebra Λ ℂ) (n₁ : W → Unit → Λ → ℂ) :
    rightMulMat A n₁ *ᵥ (fun p => A.unit p.1) = fun p => n₁ p.2 () p.1 := by
  funext ⟨i,w⟩
  have h := congrFun (rightMulR_mulVec_unit (A := A) (n₁ w ())) i
  simpa [rightMulMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply] using h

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

local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zw n)
local notation "DWn" => fun n => strType q (doubledWord n)
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R
local notation "Iu" => insUnit M xfer roots conj keep positive d hpc
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

/-- The inserted chart is determined by the insertions of the unit columns of the tail. -/
theorem chart_insert_expand (u : (Z₀).L → ℂ) (xs ys : List (Cs.X pieceSort))
    (v : LL (zw ys.length) → ℂ) :
    UC (xs ++ ys).length (Iu u [] xs ys v) =
      ∑ w, (leftMulR (frobRegAlg R) (fun i => v (i,w)) ⊗ₖ
        (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
        UC (xs ++ ys).length (Iu u [] xs ys (Uw (zw ys.length) w)) :=
  chart_expand_pure_insert (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (stringNumPass M xfer roots conj keep positive d lxfer hpc R (xs ++ ys).length)
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _)
    (stringSlices M xfer roots conj keep positive d hpc (xs ++ ys).length)
    (gapWeightI M xfer roots conj keep positive d hpc u ys xs)
    (gapDropI M xfer roots conj keep positive d hpc ys xs) v

/-- For a map from the empty word the coefficients are the entries of its right multiplication matrix. -/
theorem chart_insert_expand_right (u : (Z₀).L → ℂ) (xs ys : List (Cs.X pieceSort))
    (n₁ : (Wd) ys.length → Unit → Fin k → ℂ) :
    UC (xs ++ ys).length (Iu u [] xs ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
      (U := zw ys.length) (rightMulMat (frobRegAlg R) n₁))) =
      ∑ w, (leftMulR (frobRegAlg R) (n₁ w ()) ⊗ₖ
        (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
        UC (xs ++ ys).length (Iu u [] xs ys (Uw (zw ys.length) w)) := by
  have h : mapUnitVec M xfer roots conj keep positive d lxfer hpc R
      (U := zw ys.length) (rightMulMat (frobRegAlg R) n₁) = fun p : LL (zw ys.length) => n₁ p.2 () p.1 :=
    chart_insert_right_unit (frobRegAlg R) n₁
  rw [h]
  exact chart_insert_expand M xfer roots conj keep positive d lxfer hpc R u xs ys (fun p => n₁ p.2 () p.1)

end SymPlGH.Paper.Section15Steps
