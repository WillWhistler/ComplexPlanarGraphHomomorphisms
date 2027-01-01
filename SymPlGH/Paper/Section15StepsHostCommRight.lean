module

public import SymPlGH.Paper.Section15StepsHostCommBase
public import SymPlGH.Paper.Section15StepsBundlesFreeLists

/-!
# Right-linear maps of a wire with lists adjoined

Passing the lists through the wire identifies the right action with right
multiplication on each copy of the list algebra. A prescribed value on the
unit of each copy extends by left multiplication.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {k : ℕ} (sort : Fin k → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)

private theorem listColumns_unitIns (A : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)
    (z : F.Tup sort) (y y' : Y) :
    listColumns F sort A (z,y,y') = (A * unitIns (F := F) sort Y) (z,y) y' := by
  simp [listColumns, CodeFamily.frameUnit, Matrix.mul_apply, Fintype.sum_prod_type, unitIns]

private theorem listColumns_right_inj {A B : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
    (hA : ListRightLinear sort P A) (hB : ListRightLinear sort P B)
    (h : listColumns F sort A = listColumns F sort B) : A = B := by
  let J := unitIns (F := F) sort Y
  let U := F.framePassage P sort
  have hs : Uᴴ * U = 1 :=
    (CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).2
  have hj : A * J = B * J := by
    ext ⟨z,y⟩ y'
    rw [← listColumns_unitIns, ← listColumns_unitIns, h]
  have hpoint (a : F.Tup sort) : A * Uᴴ * pointInsR (F := F) sort Y a =
      B * Uᴴ * pointInsR (F := F) sort Y a := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc B, ← adjRight_single_unitIns,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc B, hA, hB, Matrix.mul_assoc, Matrix.mul_assoc,
      hj]
  have he : A * Uᴴ = B * Uᴴ := by
    ext p ⟨y,a⟩
    have hp := congrFun (congrFun (hpoint a) p) y
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, pointInsR, ite_and] using hp
  calc
    A = A * Uᴴ * U := by rw [Matrix.mul_assoc, hs, Matrix.mul_one]
    _ = B := by rw [he, Matrix.mul_assoc, hs, Matrix.mul_one]

private theorem listColumns_right_extend (W : Matrix (Y × F.Tup sort) Y ℂ) :
    ∃ A : Matrix (Y × F.Tup sort) (Y × F.Tup sort) ℂ,
      (∀ η, A * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η) * A) ∧ A * unitInsR (F := F) sort Y = W := by
  let L (y y' : Y) := listLeft F sort fun z => W (y,z) y'
  refine ⟨Matrix.of (fun p r => L p.1 r.1 p.2 r.2), ?_, ?_⟩
  · intro η
    ext ⟨y,z⟩ ⟨y',z'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact congrFun (congrFun (listLeft_listRight_comm F sort (fun t => W (y,t) y') η) z) z'
  · ext ⟨y,z⟩ y'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitInsR, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [L, listLeft, SymPlGH.Evaluation.Odd.Structure.leftMulM, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, F.frame_mul_unit sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- Evaluation at the unit beside each basis vector is a bijection on the right-linear maps. -/
theorem listColumns_right_linear_bijective :
    Function.Bijective (fun X : { X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ //
        ListRightLinear sort P X } => listColumns F sort X.val) := by
  refine ⟨fun A B h => Subtype.ext (listColumns_right_inj sort P A.property B.property h), ?_⟩
  intro f
  let W : Matrix (F.Tup sort × Y) Y ℂ := Matrix.of fun p y => f (p.1,p.2,y)
  let U := F.framePassage P sort
  have hu : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
    CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  obtain ⟨A, hA, ha⟩ := listColumns_right_extend sort (U * W)
  have hlin : ListRightLinear sort P (Uᴴ * A * U) := by
    intro η
    rw [adjRight_eq_conj]
    let D := ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η)
    change Uᴴ * A * U * (Uᴴ * D * U) = Uᴴ * D * U * (Uᴴ * A * U)
    have hU (K : Matrix (Y × F.Tup sort) (F.Tup sort × Y) ℂ) : U * (Uᴴ * K) = K := by
      rw [← Matrix.mul_assoc, hu.1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU]
    rw [← Matrix.mul_assoc A, hA, Matrix.mul_assoc]
  refine ⟨⟨Uᴴ * A * U, hlin⟩, ?_⟩
  funext ⟨z,y,y'⟩
  change listColumns F sort (Uᴴ * A * U) (z,y,y') = W (z,y) y'
  rw [listColumns_unitIns, Matrix.mul_assoc, framePassage_unitIns, Matrix.mul_assoc, ha,
    ← Matrix.mul_assoc, hu.2, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps.Corner
