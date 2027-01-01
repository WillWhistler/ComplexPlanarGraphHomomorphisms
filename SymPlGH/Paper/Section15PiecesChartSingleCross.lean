module

public import SymPlGH.Paper.Section15PiecesChartSingleton

/-!
# Passage of two singleton words of lifts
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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

/-- Removing the empty tails from a crossing of singleton words gives
the lift passage, with the factors reversed on the output side. -/
theorem chartSingle_cross {k : ℕ} (B Z : Obj) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) [B] [Z] =
      (liftPass M xfer roots conj keep positive d hpc (k := k) B Z).submatrix
        (chartPairLift M xfer roots conj keep positive d hpc k Z B)
        (chartPairLift M xfer roots conj keep positive d hpc k B Z) := by
  rw [liftWordCross_eq]
  ext ⟨a, z', b', ⟨⟩⟩ ⟨c, b, z, ⟨⟩⟩
  change (1 : Matrix (Fin k) (Fin k) ℂ) a c *
      wordCross M xfer roots conj keep positive d hpc [B] [Z] ((z', ()), (b', ())) ((b, ()), (z, ())) =
    (1 : Matrix (Fin k) (Fin k) ℂ) a c * bundleCross M xfer roots conj keep positive d B Z (z', b') (b, z)
  congr 1
  simp only [wordCross, bundleWordCross, Matrix.mul_apply, Fintype.sum_prod_type,
    sum_wordL_nil, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id_eq,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

end SymPlGH.Paper.Section15Steps
