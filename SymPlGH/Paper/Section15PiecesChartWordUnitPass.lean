module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15StepsBundlesUnitPass

/-!
# Passing the unit of a word of chart bundles through the doubled wire

The unit of the ordinary chart passes the doubled wire. For a word the
passage block is the product of its first block and its tail block.
The two weighted sums therefore factor, with a scalar identity on each side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

private theorem chartWord_head {L Y : Type} [Fintype L] [Fintype Y] [DecidableEq Y]
    (u : L → ℂ) (P : Matrix (Y × L) (L × Y) ℂ)
    (hp : ∀ t : Y → ℂ, P *ᵥ (fun p => u p.1 * t p.2) = fun p => t p.1 * u p.2) (l' : L) :
    ∑ l, u l • (Matrix.of fun y y' => P (y, l') (l, y')) = u l' • (1 : Matrix Y Y ℂ) := by
  ext y y'
  have h := congrFun (hp (Pi.single y' 1)) (y, l')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply,
    mul_comm] using h

private theorem chartWord_factor {L W Y : Type} [Fintype L] [Fintype W] [Fintype Y] [DecidableEq Y]
    (u : L → ℂ) (v : W → ℂ) (A : L → Matrix Y Y ℂ) (B : W → Matrix Y Y ℂ)
    (P : L × W → Matrix Y Y ℂ) {a b : ℂ}
    (hP : ∀ l w, P (l, w) = A l * B w)
    (hA : ∑ l, u l • A l = a • (1 : Matrix Y Y ℂ))
    (hB : ∑ w, v w • B w = b • (1 : Matrix Y Y ℂ)) :
    ∑ p, (u p.1 * v p.2) • P p = (a * b) • (1 : Matrix Y Y ℂ) := by
  calc
    _ = (∑ l, u l • A l) * (∑ w, v w • B w) := by
      rw [Fintype.sum_prod_type, Matrix.sum_mul]
      simp only [hP, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    _ = _ := by rw [hA, hB, Matrix.smul_mul, Matrix.one_mul, smul_smul]

private theorem chartWord_mul_blocks {L W Y : Type}
    [Fintype L] [DecidableEq L] [Fintype W] [DecidableEq W] [Fintype Y]
    (A : Matrix (Y × L) (L × Y) ℂ) (B : Matrix (Y × W) (W × Y) ℂ) (l l' : L) (w w' : W) :
    let P := (A ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix L L ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
    (Matrix.of fun y y' => P (y, (l', w')) ((l, w), y')) =
      (Matrix.of fun y y' => A (y, l') (l, y')) * (Matrix.of fun y y' => B (y, w') (w, y')) := by
  intro P
  ext y y'
  simp only [P, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zw n)
local notation "DW" => strType q [false, true]
set_option quotPrecheck false in
set_option hygiene false in
local notation "pb" => passBlockDW M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "uv" => stringUnitVec M xfer roots conj keep positive d hpc

private theorem chartWord_pass_cons (n : ℕ) (l l' : (Z₀).L) (w w' : (Wd) n) :
    pb (zw (n + 1)) (l, w) (l', w') =
      (Matrix.of fun y y' => bundlePassB M xfer roots conj keep positive d Z₀ [false, true]
        (y, l') (l, y')) * pb (zw n) w w' :=
  chartWord_mul_blocks (bundlePassB M xfer roots conj keep positive d Z₀ [false, true])
    (liftWordPassDW M xfer roots conj keep positive d hpc (zw n)) l l' w w'

/-- The tensor power of a unit passing the doubled wire also passes the doubled wire. -/
theorem chartWord_unit_pass (u : (Z₀).L → ℂ)
    (hu : ∀ t : DW → ℂ, bundlePassB M xfer roots conj keep positive d Z₀ [false, true] *ᵥ
      (fun p => u p.1 * t p.2) = fun p => t p.1 * u p.2) :
    ∀ (n : ℕ) (w' : (Wd) n), ∑ w, uv u n w • pb (zw n) w w' = uv u n w' • (1 : Matrix DW DW ℂ) := by
  intro n
  induction n with
  | zero =>
    intro w'
    change ∑ w : Unit, (1 : ℂ) • pb [] w w' = (1 : ℂ) • (1 : Matrix DW DW ℂ)
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    rintro ⟨l', w'⟩
    exact chartWord_factor u (uv u n) _ (fun w => pb (zw n) w w') (fun p => pb (zw (n + 1)) p (l', w'))
      (fun l w => chartWord_pass_cons M xfer roots conj keep positive d hpc n l l' w w')
      (chartWord_head u _ hu l') (ih w')

/-- One unit acts as the identity of the unscaled chart and passes the doubled wire at every word length. -/
theorem chartWord_unit_exists :
    ∃ u : (Z₀).L → ℂ, (∑ l, u l • chartSlices M xfer roots conj keep positive d hpc l) = 1 ∧
      ∀ (n : ℕ) (w' : (Wd) n), ∑ w, uv u n w • pb (zw n) w w' = uv u n w' • (1 : Matrix DW DW ℂ) := by
  obtain ⟨u₀, h₀, h₁⟩ := chartSlices_unit_exists M xfer roots conj keep positive d hpc
  exact ⟨u₀ *ᵥ (fun _ => 1), h₁, chartWord_unit_pass M xfer roots conj keep positive d hpc _
    (bundlePass_unit M xfer roots conj keep positive d Z₀ u₀ h₀ [false, true]).2⟩

end SymPlGH.Paper.Section15Steps

