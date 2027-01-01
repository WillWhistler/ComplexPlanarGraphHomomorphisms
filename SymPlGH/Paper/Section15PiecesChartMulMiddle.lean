module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCross
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord

/-!
# The product of adjacent words before cutting

Pass the middle two inputs through one another, then apply the two separate
products. The regrouping casts use the same bracketing as the signed product.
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

/-- Regroup the four input words for the crossing of the two middle words. -/
theorem chart_mul_middle_reassoc {α : Type*} (A B C D : List α) :
    (A ++ B) ++ (C ++ D) = (A ++ (B ++ C)) ++ D :=
  (List.append_assoc (A ++ B) C D).symm.trans
    (congrArg (fun W => W ++ D) (List.append_assoc A B C))

section Coordinates

variable {H W : Type} [Fintype H] [Fintype W] [DecidableEq H] [DecidableEq W]

private def chart_middle_matrix (X : Matrix (H × W) (W × H) ℂ) :
    Matrix ((H × H) × (W × W)) ((H × W) × (H × W)) ℂ :=
  fun a b => (1 : Matrix H H ℂ) a.1.1 b.1.1 * X (a.1.2, a.2.1) (b.1.2, b.2.1) *
    (1 : Matrix W W ℂ) a.2.2 b.2.2

private theorem chart_mul_middle_core (X : Matrix (H × W) (W × H) ℂ)
    (μ : Matrix H (H × H) ℂ) (ν : Matrix W (W × W) ℂ) :
    wordMul X μ ν = (μ ⊗ₖ ν) * chart_middle_matrix X := by
  ext ⟨h,w⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [wordMul, Matrix.mul_apply, chart_middle_matrix, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Coordinates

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


local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc
local notation "WX" => wordCross M xfer roots conj keep positive d hpc
local notation "WB" => wordCrossB M xfer roots conj keep positive d hpc
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
local notation "WAs" => wordAssoc M xfer roots conj keep positive d hpc

private theorem chart_middle_cast_left {A A' : List LO} (B : List LO) (h : A = A')
    (x : WL (A ++ B)) :
    WA A' B (Equiv.cast (congrArg WL (congrArg (fun T => T ++ B) h)) x) =
      (Equiv.cast (congrArg WL h) (WA A B x).1, (WA A B x).2) := by
  subst A'
  rfl

/-- The regrouped splitting leaves all four coordinates in the same order. -/
theorem chart_middle_wordAppend (A B C D : List LO)
    (h : (A ++ B) ++ (C ++ D) = (A ++ (B ++ C)) ++ D) (x : WL ((A ++ B) ++ (C ++ D))) :
    WA (A ++ (B ++ C)) D (Equiv.cast (congrArg WL h) x) =
      let p := WA (A ++ B) (C ++ D) x
      let a := WA A B p.1
      let b := WA C D p.2
      ((WA A (B ++ C)).symm (a.1, (WA B C).symm (a.2, b.1)), b.2) := by
  let t := (WAs (A ++ B) C D).symm x
  have hs : Equiv.cast (congrArg WL h) x =
      Equiv.cast (congrArg WL (congrArg (fun T => T ++ D) (List.append_assoc A B C))) t := by
    simp [t, SignedCoordsAt.wordAssoc_symm_eq_cast]
  rw [hs, chart_middle_cast_left M xfer roots conj keep positive d hpc D (List.append_assoc A B C),
    ← SignedCoordsAt.wordAssoc_eq_cast]
  simp only [t, wordAppend_wordAssoc_symm]
  refine Prod.ext ?_ rfl
  apply (WA A (B ++ C)).injective
  simp only [wordAppend_wordAssoc, Equiv.apply_symm_apply]

/-- The uncut product of two words is the tensor of the two products following the middle crossing. -/
theorem chart_mul_middle (U V : List LO)
    (μ : Matrix (WL U) (WL U × WL U) ℂ) (ν : Matrix (WL V) (WL V × WL V) ℂ) :
    (wordMul (WX V U) μ ν).submatrix (WA U V)
      ((WA (U ++ V) (U ++ V)).trans (Equiv.prodCongr (WA U V) (WA U V))) =
    WT (μ.submatrix id (WA U U)) (ν.submatrix id (WA V V)) *
      (WT (WT (1 : Matrix (WL U) (WL U) ℂ) (WB V U)) (1 : Matrix (WL V) (WL V) ℂ)).submatrix
        (Equiv.cast (congrArg WL (chart_mul_middle_reassoc U U V V)))
        (Equiv.cast (congrArg WL (chart_mul_middle_reassoc U V U V))) := by
  rw [chart_mul_middle_core,
    ← Matrix.submatrix_mul_equiv _ _ _ ((WA (U ++ U) (V ++ V)).trans (Equiv.prodCongr (WA U U) (WA V V)))]
  congr 1
  ext a b
  simp only [chart_middle_matrix, wordTensor, wordCrossB, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [chart_middle_wordAppend M xfer roots conj keep positive d hpc U U V V
      (chart_mul_middle_reassoc U U V V) a,
    chart_middle_wordAppend M xfer roots conj keep positive d hpc U V U V
      (chart_mul_middle_reassoc U V U V) b]
  simp only [Matrix.one_apply, Equiv.apply_symm_apply]
  rfl

end SymPlGH.Paper.Section15Steps
