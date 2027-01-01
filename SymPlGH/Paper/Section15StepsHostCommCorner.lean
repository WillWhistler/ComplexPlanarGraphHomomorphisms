module

public import SymPlGH.Paper.Section15StepsHostCommBase

/-! Columns of maps of a wire with the list algebra adjoined. -/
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


/-- The commutant on the cut wire. Its elements are extended by zero outside the cut. -/
def listRightCorner (p : F.Tup sort → ℂ) :
    Submodule ℂ (Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) where
  carrier := {X | ListRightLinear sort P X ∧ adjLeft F sort p * X = X ∧ X * adjLeft F sort p = X}
  zero_mem' := ⟨fun _ => by rw [Matrix.zero_mul, Matrix.mul_zero], Matrix.mul_zero _, Matrix.zero_mul _⟩
  add_mem' := by
    rintro X W ⟨h, hl, hr⟩ ⟨g, gl, gr⟩
    exact ⟨fun a => by rw [Matrix.add_mul, Matrix.mul_add, h a, g a],
      by rw [Matrix.mul_add, hl, gl], by rw [Matrix.add_mul, hr, gr]⟩
  smul_mem' := by
    rintro c X ⟨h, hl, hr⟩
    exact ⟨fun a => by rw [Matrix.smul_mul, Matrix.mul_smul, h a],
      by rw [Matrix.mul_smul, hl], by rw [Matrix.smul_mul, hr]⟩

theorem listRightCorner_mul (p : F.Tup sort → ℂ)
    {X W : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
    (h : X ∈ listRightCorner sort P p) (g : W ∈ listRightCorner sort P p) :
    X * W ∈ listRightCorner sort P p :=
  ⟨fun a => by rw [Matrix.mul_assoc, g.1 a, ← Matrix.mul_assoc, h.1 a, Matrix.mul_assoc],
    by rw [← Matrix.mul_assoc, h.2.1], by rw [Matrix.mul_assoc, g.2.2]⟩

theorem listRightCorner_unit {p : F.Tup sort → ℂ} (hp : F.frameProd sort p p = p) :
    adjLeft F sort p ∈ listRightCorner sort P p := by
  have e : adjLeft (Y := Y) F sort p * adjLeft F sort p = adjLeft F sort p :=
    (adjLeft_mul F sort p p).symm.trans (congrArg (adjLeft (Y := Y) F sort) hp)
  exact ⟨adjLeft_adjRight_comm F sort P p, e, e⟩

theorem listColumns_left (p : F.Tup sort → ℂ) (X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) :
    listColumns F sort (adjLeft F sort p * X) =
      adjLeft (Y := Y × Y) F sort p *ᵥ listColumns F sort X := by
  funext ⟨n,x,y⟩
  simp only [listColumns, adjLeft, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [Prod.mk.injEq, ite_and, mul_ite, ite_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The linear map evaluating a supported operator on the free generators. -/
def cornerColumns (p : F.Tup sort → ℂ) :
    listRightCorner sort P p →ₗ[ℂ] (F.Tup sort × (Y × Y) → ℂ) where
  toFun X := listColumns F sort X.val
  map_add' X W := by
    ext t
    simp [listColumns, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext t
    simp [listColumns, mul_assoc, Finset.mul_sum]

theorem listRightLinear_sandwich (p : F.Tup sort → ℂ)
    {X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ} (h : ListRightLinear sort P X) :
    ListRightLinear sort P (adjLeft F sort p * (X * adjLeft F sort p)) := by
  intro a
  rw [Matrix.mul_assoc, Matrix.mul_assoc, adjLeft_adjRight_comm F sort P,
    ← Matrix.mul_assoc X, h a, Matrix.mul_assoc, ← Matrix.mul_assoc, adjLeft_adjRight_comm F sort P,
    Matrix.mul_assoc]

theorem listRightCorner_iff (p : F.Tup sort → ℂ) (hp : F.frameProd sort p p = p)
    {X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ} (h : ListRightLinear sort P X) :
    X ∈ listRightCorner sort P p ↔ adjLeft F sort p * (X * adjLeft F sort p) = X := by
  have hi := (listRightCorner_unit sort P hp).2.1
  constructor
  · exact fun hx => by rw [hx.2.2, hx.2.1]
  · intro hx
    refine ⟨h, ?_, ?_⟩
    · conv_lhs => rw [← hx, ← Matrix.mul_assoc, hi]
      exact hx
    · conv_lhs => rw [← hx, Matrix.mul_assoc, Matrix.mul_assoc, hi]
      exact hx

end SymPlGH.Paper.Section15Steps.Corner

