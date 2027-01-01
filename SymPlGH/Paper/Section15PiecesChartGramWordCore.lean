module

public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# The two unit tests for the product on a lifted chart

Fixing a bundle coordinate on the left and inserting the numbering unit
leaves the inverse passage in the product. On the right the inverse
passage takes the numbering unit through unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Λ H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype H] [DecidableEq H]

/-- The bundle product with the numbering carried on the first factor. -/
def chartGramWordMul (Λ : Type) [DecidableEq Λ] (μ : Matrix H (H × H) ℂ) :
    Matrix (Λ × H) ((Λ × H) × H) ℂ :=
  ((1 : Matrix Λ Λ ℂ) ⊗ₖ μ).submatrix id (Equiv.prodAssoc _ _ _)

variable (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ) (μ : Matrix H (H × H) ℂ)

private theorem gram_word_right_on_unit (n : Λ) (h : H) (x : Λ) (t : H) :
    (numberedRightAct A Q (Pi.single n 1) *ᵥ chartPure A.unit (Pi.single h 1)) (x,t) =
      Q.cinv (x,t) (h,n) := by
  simp only [numberedRightAct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    chartPure, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have haux (r : Λ) : ∑ i, A.mul x (i,r) * Q.cinv (r,t) (h,n) * A.unit i =
      (if x = r then 1 else 0) * Q.cinv (r,t) (h,n) := by
    rw [← A.unit_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [haux]

private theorem gram_word_inverse_unit (hq : Q.PassUnit A) (i : Λ) (j a : H) :
    ∑ n, Q.cinv (i,j) (a,n) * A.unit n = if j = a then A.unit i else 0 := by
  have h := congrFun (congrFun (cinv_mul_unitColsRight A Q hq) (i,j)) a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitColsRight, unitCols, Matrix.of_apply,
    mul_ite, mul_zero] at h
  rw [← h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

private theorem gram_word_right_unit
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (hq : Q.PassUnit A) :
    ∑ n, A.unit n • numberedRightAct A Q (Pi.single n 1) = 1 := by
  ext ⟨x,t⟩ ⟨i,h⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, numberedRightAct, Matrix.of_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have haux (r : Λ) : ∑ n, A.unit n * (A.mul x (i,r) * Q.cinv (r,t) (h,n)) =
      A.mul x (i,r) * (if t = h then A.unit r else 0) := by
    rw [← gram_word_inverse_unit A Q hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [Matrix.one_apply, Prod.mk.injEq, haux]
  by_cases he : t = h
  · simp only [he, ite_true, and_true]
    rw [← hmu]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [he]

private theorem gram_word_sum_if {I : Type} [Fintype I] (p : Prop) [Decidable p] (f : I → ℂ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases hp : p <;> simp [hp]

/-- The columns for left multiplication by a single bundled coordinate. -/
theorem chart_gram_mul_head (h : H) (b : Λ × H → ℂ) :
    liftChartProduct A Q μ (chartPure A.unit (Pi.single h 1)) b =
      ((chartGramWordMul Λ μ * (Q.cinv ⊗ₖ (1 : Matrix H H ℂ))).submatrix id
        (fun p : Λ × H => ((h,p.1),p.2))) *ᵥ b := by
  rw [liftChartProduct_eq_rightAct]
  funext ⟨x,g⟩
  simp only [gram_word_right_on_unit]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Matrix.mul_apply, chartGramWordMul, Matrix.kroneckerMap_apply,
    Equiv.prodAssoc_apply, id_eq, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, gram_word_sum_if, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, l]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The columns for right multiplication by a single bundled coordinate. -/
theorem chart_gram_mul_tail
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (hq : Q.PassUnit A) (l : H) (a : Λ × H → ℂ) :
    liftChartProduct A Q μ a (chartPure A.unit (Pi.single l 1)) =
      ((chartGramWordMul Λ μ).submatrix id (fun p => (p,l))) *ᵥ a := by
  have he (p : Λ × H) : ∑ n, A.unit n * (numberedRightAct A Q (Pi.single n 1) *ᵥ a) p = a p := by
    have h := congrArg (fun T => (T *ᵥ a) p) (gram_word_right_unit A Q hmu hq)
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.one_mulVec] using h
  rw [liftChartProduct_eq_rightAct]
  funext ⟨x,g⟩
  simp only [chartPure, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    gram_word_sum_if, Finset.sum_ite_eq', Finset.mem_univ, ite_true, he]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.submatrix_apply,
    chartGramWordMul, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, id_eq, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, gram_word_sum_if,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq Λ] in
private theorem gram_word_head_blocks (G : Matrix (Λ × H) (Λ × H) ℂ)
    (N : Matrix (Λ × H) ((H × Λ) × H) ℂ)
    (h : ∀ h, G * N.submatrix id (fun p : Λ × H => ((h,p.1),p.2)) =
      N.submatrix id (fun p : Λ × H => ((h,p.1),p.2)) * G) :
    G * N = N * ((1 : Matrix H H ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext x ⟨⟨a,n⟩,l⟩
  have hh := congrFun (congrFun (h a) x) (n,l)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq] at hh
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.prodAssoc_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    gram_word_sum_if, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hh

/-- Commutation with multiplication by a fixed left input implies the
matrix identity with the second input carried past the first. -/
theorem chart_gram_word_left_core (G : Matrix (Λ × H) (Λ × H) ℂ)
    (hl : ∀ a b, G *ᵥ liftChartProduct A Q μ a b = liftChartProduct A Q μ a (G *ᵥ b)) :
    G * chartGramWordMul Λ μ = chartGramWordMul Λ μ *
      ((Q.cinv ⊗ₖ (1 : Matrix H H ℂ)) *
        ((1 : Matrix H H ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (Q.c ⊗ₖ (1 : Matrix H H ℂ))) := by
  have hh := gram_word_head_blocks G (chartGramWordMul Λ μ * (Q.cinv ⊗ₖ (1 : Matrix H H ℂ))) (by
    intro h
    refine Matrix.ext_iff_mulVec.mpr fun b => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← chart_gram_mul_head A Q μ h,
      ← chart_gram_mul_head A Q μ h, hl])
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hh, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Q.cinv_c, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.mul_one]

/-- Commutation with multiplication by a fixed right input implies the
matrix identity with the first input acting on its own factor. -/
theorem chart_gram_word_right_core
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (hq : Q.PassUnit A) (G : Matrix (Λ × H) (Λ × H) ℂ)
    (hr : ∀ a b, G *ᵥ liftChartProduct A Q μ a b = liftChartProduct A Q μ (G *ᵥ a) b) :
    G * chartGramWordMul Λ μ = chartGramWordMul Λ μ * (G ⊗ₖ (1 : Matrix H H ℂ)) := by
  have hh (l : H) : G * (chartGramWordMul Λ μ).submatrix id (fun p => (p,l)) =
      (chartGramWordMul Λ μ).submatrix id (fun p => (p,l)) * G := by
    refine Matrix.ext_iff_mulVec.mpr fun a => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← chart_gram_mul_tail A Q μ hmu hq l,
      ← chart_gram_mul_tail A Q μ hmu hq l, hr]
  ext x ⟨p,l⟩
  have h := congrFun (congrFun (hh l) x) p
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

end SymPlGH.Paper.Section15Steps
