module

public import SymPlGH.Paper.Section15StepsHostCommBase

/-!
# Multiplication in unit-column coordinates

Pass the list through the wire to expand a column as a sum of right
translates of the unit. A right-linear left factor commutes with each
translate, so the product uses only the two sets of unit columns.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Paper.Section15Steps.Corner
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {k : ℕ} (sort : Fin k → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)


/-- The column product, with the second column passed through the wire. -/
def listColumnProd (t s : F.Tup sort × (Y × Y) → ℂ) : F.Tup sort × (Y × Y) → ℂ :=
  fun p => ∑ z, (adjRight F sort P
    (fun i => (F.framePassage P sort *ᵥ (fun u => s (u.1,u.2,p.2.2))) (z,i)) *ᵥ
    (fun v => t (v.1,v.2,z))) (p.1,p.2.1)

private theorem mulVec_listColumns (X W : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) (y : Y) :
    X *ᵥ (fun u => listColumns F sort W (u.1,u.2,y)) =
      fun u => listColumns F sort (X * W) (u.1,u.2,y) := by
  funext u
  simp only [listColumns, CodeFamily.frameUnit, mul_one, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_comm

private theorem listColumns_adjRight_apply (η : F.Tup sort → ℂ) (v : F.Tup sort × Y) (z : Y) :
    listColumns F sort (adjRight F sort P η) (v.1,v.2,z) =
      ∑ i, (F.framePassage P sort)ᴴ v (z,i) * η i := by
  simp only [listColumns, CodeFamily.frameUnit, mul_one, adjRight, rightActM, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Passing through the wire gives the coefficients of the right translates of the unit. -/
theorem listColumns_expand_right (w : F.Tup sort × Y → ℂ) :
    w = ∑ z, fun v => listColumns F sort
      (adjRight F sort P (fun i => (F.framePassage P sort *ᵥ w) (z,i))) (v.1,v.2,z) := by
  have hu : (F.framePassage P sort)ᴴ * F.framePassage P sort = 1 :=
    (CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).2
  calc
    w = (F.framePassage P sort)ᴴ *ᵥ (F.framePassage P sort *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
    _ = _ := by
      funext v
      simp only [Finset.sum_apply, listColumns_adjRight_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- The column formula for a product needs right linearity only for the first factor. -/
theorem listColumns_mul {X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
    (hX : ListRightLinear sort P X) (W : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) :
    listColumns F sort (X * W) = listColumnProd sort P (listColumns F sort X) (listColumns F sort W) := by
  funext ⟨n,x,y⟩
  have h := mulVec_listColumns sort X W y
  rw [listColumns_expand_right sort P (fun u => listColumns F sort W (u.1,u.2,y)),
    Matrix.mulVec_sum] at h
  rw [← congrFun h (n,x), Finset.sum_apply]
  unfold listColumnProd
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_listColumns, hX, mulVec_listColumns]

end SymPlGH.Paper.Section15Steps.Corner
