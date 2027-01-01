module

public import SymPlGH.Paper.Section15PiecesHomBlocks

/-!
# Trace of the projection onto right module maps

The matrix units give diagonal coefficients whose sum uses just the partial
trace of the source and the right support equation of the target.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker Matrix

private theorem homTrace_units {I : Type} [Fintype I] [DecidableEq I]
    (T : Module.End ℂ (Matrix I I ℂ)) :
    LinearMap.trace ℂ _ T = ∑ p, ∑ q, T (Matrix.single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ I I)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp [Matrix.stdBasis]

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

omit [Fintype Y] in
private theorem homTrace_extendBlocks_single (A : RegAlgebra Λ ℂ)
    (i j k l : Y) (x y a s : Λ) :
    extendBlocks A (Matrix.single (i,x) (j,y) 1) (k,a) (l,s) =
      if i = k then (if j = l then A.mul a (x,s) * A.unit y else 0) else 0 := by
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [extendBlocks_apply, leftMulR, Matrix.mulVec, dotProduct, Matrix.single_apply, hi, hj,
      ite_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

private theorem homTrace_diag (A : RegAlgebra Λ ℂ) (G E : Matrix (Y × Λ) (Y × Λ) ℂ)
    (p q : Y × Λ) :
    rightHomProj A G E (Matrix.single p q 1) p q =
      ∑ z : Λ × Λ, E p (p.1,z.1) * A.mul z.1 (p.2,z.2) *
        (G (q.1,z.2) q * A.unit q.2) := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  rw [rightHomProj_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [homTrace_extendBlocks_single, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · intro l _ hl
      simp [homTrace_extendBlocks_single, Ne.symm hl]
    · simp
  · intro k _ hk
    simp [Matrix.mul_apply, Fintype.sum_prod_type, homTrace_extendBlocks_single, Ne.symm hk]
  · simp

omit [DecidableEq Y] in
private theorem homTrace_source (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (G : Matrix (Y × Λ) (Y × Λ) ℂ) (sp : Λ → ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, G (j,a) (j,b) = d * leftMulR A sp a b) (s : Λ) :
    (∑ q : Y × Λ, G (q.1,s) q * A.unit q.2) = d * sp s := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_mul, hptr, mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun x => d * x) (congrFun (StepsBimoduleMaps.leftMulR_mulVec_unit A hmu sp) s)

/-- The dimension count via the trace of the right Hom projection. -/
theorem trace_rightHomProj (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (G E : Matrix (Y × Λ) (Y × Λ) ℂ) (sp : Λ → ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, G (j,a) (j,b) = d * leftMulR A sp a b)
    (hs : E * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A sp) = E) :
    LinearMap.trace ℂ _ (rightHomProj A G E) = d * E.trace := by
  rw [homTrace_units, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [homTrace_diag]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, homTrace_source A hmu G sp d hptr]
  rw [Fintype.sum_prod_type, Matrix.diag_apply]
  have he : (∑ a, E p (p.1,a) * rightMulR A sp a p.2) = E p p := by
    rw [← mul_one_kron_apply, hs]
  rw [← he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rightMulR, Matrix.of_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

end SymPlGH.Paper.Section15Steps
