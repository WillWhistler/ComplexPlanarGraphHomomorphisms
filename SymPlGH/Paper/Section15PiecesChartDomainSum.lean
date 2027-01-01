module

public import SymPlGH.Paper.Section15PiecesChartDomainLaws

/-!
# Sum of all pairs of numbered summands in the chart

Summing over the second label removes the operator carried past the first
bundle. Summing over the first leaves the action on the numbering alone.
Compressing along the isometric identification of the product bundle
preserves this action.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

private theorem chartDomain_pair_sum
    {X Y Z ι : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype ι]
    (L : Matrix X X ℂ) (U : Matrix (Y × Y) Z ℂ) (hU : Uᴴ * U = 1)
    (A : ι → Matrix (X × Y) (X × Y) ℂ) (hA : ∑ i, A i = 1)
    (B : ι → Matrix ((X × Y) × Y) ((X × Y) × Y) ℂ) (hB : ∑ j, B j = 1) :
    let T := fun i j => (((L ⊗ₖ (1 : Matrix Y Y ℂ)) * A i) ⊗ₖ (1 : Matrix Y Y ℂ)) * B j
    let s := (Equiv.prodAssoc X Y Y).symm
    let W := (1 : Matrix X X ℂ) ⊗ₖ U
    ∑ i, ∑ j, Wᴴ * (T i j).submatrix s s * W = L ⊗ₖ (1 : Matrix Z Z ℂ) := by
  intro T s W
  have hT : ∑ i, ∑ j, T i j = (L ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    unfold T
    simp only [← Matrix.mul_sum, hB, Matrix.mul_one]
    rw [← sum_kronecker_place, ← Matrix.mul_sum, hA, Matrix.mul_one]
  calc
    _ = Wᴴ * (∑ i, ∑ j, T i j).submatrix s s * W := by
      simp only [submatrix_finsum, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by
      rw [hT]
      unfold s W
      rw [Matrix.kronecker_assoc', Matrix.one_kronecker_one, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, hU]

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

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The carried numbered summands sum to the identity. -/
theorem chartDomain_after_sum :
    ∑ j, afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) = 1 := by
  calc
    _ = afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
        (∑ j, zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) := by
      unfold afterBundle
      rw [kronecker_sum_place, submatrix_finsum, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by rw [zeroAlgSummand_sum, afterBundle_one]

/-- The sum over all pairs of chart domain operators is the left action of the cut on the numbered bundle. -/
theorem chartDomainProj_sum_pairs (e : Fin k → ℂ) :
    ∑ i, ∑ j, chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
        (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ℂ) :=
  chartDomain_pair_sum (leftMulR (frobRegAlg R) e) (zeroAlgU M xfer roots conj keep positive d hpc)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc).1
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R)
    (zeroAlgSummand_sum M xfer roots conj keep positive d lxfer hpc R)
    (fun j => afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j))
    (chartDomain_after_sum M xfer roots conj keep positive d lxfer hpc R)

end SymPlGH.Paper.Section15Steps

