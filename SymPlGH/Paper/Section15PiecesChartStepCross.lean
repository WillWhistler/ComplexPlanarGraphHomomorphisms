module

public import SymPlGH.Paper.Section15PiecesChartStepCrossCoords
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Passing a word of lifts through its next chart bundle

In the coordinates separating the single chart bundle, the crossing of
the lifts is the ordinary crossing beside the identity of the numbering.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chartStep_single {Y : Type} [Fintype Y] [DecidableEq Y]
    (C : Matrix (Y × Y) (Y × Y) ℂ) (z a b t : Y) :
    let Q : Matrix (Unit × Y) (Y × Unit) ℂ := Matrix.of fun p r => if p.2 = r.1 then 1 else 0
    (((1 : Matrix Y Y ℂ) ⊗ₖ Q).submatrix (Equiv.prodAssoc _ _ _) id *
      (C ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm) ((z, ()), a) (b, (t, ())) = C (z, a) (b, t) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem chartStep_cons_entry {Y H W : Type}
    [Fintype Y] [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W]
    (A : Matrix ((Y × Unit) × H) (H × (Y × Unit)) ℂ)
    (B : Matrix ((Y × Unit) × W) (W × (Y × Unit)) ℂ)
    (z : Y) (a : H) (u : W) (b : H) (v : W) (t : Y) :
    ((A ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix H H ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
      ((z, ()), a, u) ((b, v), (t, ())) =
    ∑ m, A ((z, ()), a) (b, (m, ())) * B ((m, ()), u) (v, (t, ())) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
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
local notation "LL" => liftL M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc

local notation "WC" => wordCross M xfer roots conj keep positive d hpc
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc
local notation "BC" => bundleWordCross M xfer roots conj keep positive d hpc Z₀ [Z₀]
local notation "CC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀

/-- Erasing the singleton tail identifies the unnumbered crossing with the recursive chart crossing. -/
theorem chartStep_word_cross (n : ℕ) (z : (Z₀).L) (u v : (Wd) n) (t : (Z₀).L) :
    WC (zw n) [Z₀] ((z, ()), u) (v, (t, ())) = XX n (z, u) (v, t) := by
  induction n generalizing z with
  | zero =>
    change (if (z, ()) = (t, ()) then (1 : ℂ) else 0) = if z = t then 1 else 0
    simp
  | succ n ih =>
    obtain ⟨a,u⟩ := u
    obtain ⟨b,v⟩ := v
    refine (chartStep_cons_entry BC (WC (zw n) [Z₀]) z a u b v t).trans ?_
    rw [chartWord_past_succ]
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun m _ =>
      congrArg₂ (· * ·) (chartStep_single CC z a b m) (ih m u v)

/-- The reindexed crossing with a singleton is the first-step passage beside the numbering. -/
theorem chart_step_cross {k : ℕ} (n : ℕ) :
    (liftWordCross M xfer roots conj keep positive d hpc (k := k) (zw n) [Z₀]).submatrix
      (chartStepOutput M xfer roots conj keep positive d hpc (k := k) n).symm
      (chartStepInput M xfer roots conj keep positive d hpc (k := k) n).symm =
    chartStepPass (Fin k) (XX n) := by
  ext ⟨⟨a,z⟩,u⟩ ⟨⟨b,v⟩,t⟩
  change (1 : Matrix (Fin k) (Fin k) ℂ) a b *
      WC (zw n) [Z₀] ((z, ()), u) (WA (zw n) [Z₀] ((WA (zw n) [Z₀]).symm (v, (t, ())))) =
    (1 : Matrix (Fin k) (Fin k) ℂ) a b * XX n (z, u) (v, t)
  rw [Equiv.apply_symm_apply, chartStep_word_cross]

end SymPlGH.Paper.Section15Steps

