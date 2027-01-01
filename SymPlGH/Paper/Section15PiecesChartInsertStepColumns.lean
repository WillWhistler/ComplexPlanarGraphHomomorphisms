module

public import SymPlGH.Paper.Section15PiecesPassedSlice
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Right-linear extension of the insertion identity

The passage blocks and the transported right action are read at the unit.
Their right-linear extensions use respectively the passed slice and the left
multiplication in the passed coordinates.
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


variable {Λ Y W : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype W]

private theorem chart_insert_left_cols (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (D : Matrix Λ Λ ℂ) (B : Matrix Y Y ℂ) :
    (leftMulR A (D *ᵥ A.unit) ⊗ₖ B) * unitCols A = (D ⊗ₖ B) * unitCols A := by
  ext ⟨i,y⟩ z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, unitCols,
    Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [mul_right_comm _ (B y z), ← Finset.sum_mul]
  exact congrArg (fun t => t * B y z)
    (congrFun (StepsBimoduleMaps.leftMulR_mulVec_unit A hmu (D *ᵥ A.unit)) i)

private theorem chart_insert_right_cols (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (a : Λ → ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ leftMulR A a) * unitColsRight A =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A a) * unitColsRight A := by
  ext ⟨y,i⟩ z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitColsRight, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hy : y = z
  · simp only [hy, ↓reduceIte]
    exact congrFun ((StepsBimoduleMaps.leftMulR_mulVec_unit A hmu a).trans (rightMulR_mulVec_unit (A := A) a).symm) i
  · simp [hy]

private theorem chart_insert_left_pass (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (P : RefPassage Λ Y ℂ) (a : Λ → ℂ) :
    RightLin A P P (P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ leftMulR A a) * P.c) := by
  intro z
  unfold SymPlGH.Evaluation.Odd.Record.passRightAct
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul, ← Matrix.mul_assoc _ _ P.c,
    ← Matrix.mul_kronecker_mul, leftMulR_rightMulR_comm A hA, Matrix.mul_kronecker_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul]

/-- Extension from the unit columns to the whole right module. -/
theorem chart_insert_extend (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (E : Matrix (Λ × Y) (Λ × Y) ℂ)
    (hE : ∀ z, E * numberedRightAct A P z = numberedRightAct A P z * E)
    (D : W → Matrix Λ Λ ℂ) (B : W → Matrix Y Y ℂ) (a : Λ → ℂ)
    (he : ∑ w, E * (D w ⊗ₖ B w) = E * numberedRightAct A P a) :
    ∑ w, E * (leftMulR A (D w *ᵥ A.unit) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B w) =
      E * (P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ leftMulR A a) * P.c) := by
  have heR : RightLin A P P E := by
    intro z
    rw [passRightAct_eq_numbered A hA hmu P hL hU]
    exact hE z
  refine rightLin_eq_of_unitCols A A.unit_mul P P hU ?_ (heR.mul (chart_insert_left_pass A hA P a)) ?_
  · intro z
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact ((heR.mul (leftMul_comm_rightAct A hA P hL (D w *ᵥ A.unit))).mul
      (passedSlice_rightLinear A P (B w))) z
  · calc
      _ = (∑ w, E * (D w ⊗ₖ B w)) * unitCols A := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mul_assoc, passedSlice_unitCols A P hU, Matrix.mul_assoc E,
          ← Matrix.mul_assoc _ _ (unitCols A), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          chart_insert_left_cols A hmu, Matrix.mul_assoc]
      _ = _ := by
        rw [he, ← passRightAct_eq_numbered A hA hmu P hL hU, SymPlGH.Evaluation.Odd.Record.passRightAct]
        simp only [Matrix.mul_assoc, c_mul_unitCols A P hU, chart_insert_right_cols A hmu]

end SymPlGH.Paper.Section15Steps
