module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesChartStepCrossCoords
public import SymPlGH.Paper.Section15PiecesChartSingleton

/-!
# Products of lifts before and after the crossing of one chart bundle

On the input side the extra letter carries the identity. On the output
side the word acts behind the first letter by its numbered passage.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zw n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "w₁" => chartStepInput M xfer roots conj keep positive d hpc (k := k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "w₂" => chartStepOutput M xfer roots conj keep positive d hpc (k := k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

/-- A word operator with a final identity letter in the input coordinates. -/
theorem chart_step_prod_input (n : ℕ) (A : Matrix (LL k (zw n)) (LL k (zw n)) ℂ) :
    (LP A (1 : Matrix (LL k [Z₀]) (LL k [Z₀]) ℂ)).submatrix (w₁ n).symm (w₁ n).symm =
      A ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one]
  ext i j
  simp only [Matrix.submatrix_apply, chartStepInput, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
  have h := Matrix.submatrix_one_equiv (α := ℂ) (Equiv.prodPUnit (Z₀).L).symm
  exact congrArg (fun c => A i.1 j.1 * c) (congrFun (congrFun h i.2) j.2)

private theorem step_after_reindex {m : ℕ} {Y X : Type} [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] (c : Matrix (Y × Fin m) (Fin m × Y) ℂ)
    (A : Matrix (Fin m × X) (Fin m × X) ℂ) :
    ((passOver c A).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) = chartStepAfter c A := by
  rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  rfl

/-- A word operator carried past a leading identity letter. -/
theorem chart_step_prod_output_one (n : ℕ) (A : Matrix (LL k (zw n)) (LL k (zw n)) ℂ) :
    (LP (1 : Matrix (LL k [Z₀]) (LL k [Z₀]) ℂ) A).submatrix (w₂ n).symm (w₂ n).symm =
      chartStepAfter (R.carrierPass V₀) A := by
  rw [liftWordProd_single_left]
  exact step_after_reindex (R.carrierPass V₀) A

/-- The product of one letter and a word in the output coordinates. -/
theorem chart_step_prod_output (n : ℕ) (F : Matrix (Fin k × (Z₀).L) (Fin k × (Z₀).L) ℂ)
    (A : Matrix (LL k (zw n)) (LL k (zw n)) ℂ) :
    (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [Z₀]) (U' := [Z₀])
        (F.submatrix (sL Z₀) (sL Z₀)) A).submatrix (w₂ n).symm (w₂ n).symm =
      (F ⊗ₖ (1 : Matrix ((Wd) n) ((Wd) n) ℂ)) * chartStepAfter (R.carrierPass V₀) A := by
  rw [liftWordProd_split, Matrix.submatrix_mul _ _ _ _ _ (w₂ n).symm.bijective, chart_step_prod_output_one]
  congr 1
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one]
  ext ⟨⟨i, x⟩, w⟩ ⟨⟨j, y⟩, v⟩
  rfl

end SymPlGH.Paper.Section15Steps
