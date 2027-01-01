module

public import SymPlGH.Paper.Section15StepsHostCommCorner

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


/-- The range of a supporting projection, given as the subspace of fixed vectors. -/
def listFixed {I : Type} [Fintype I] (D : Matrix I I ℂ) : Submodule ℂ (I → ℂ) where
  carrier := {x | D *ᵥ x = x}
  zero_mem' := Matrix.mulVec_zero _
  add_mem' := fun {x y} hx hy => by
    change D *ᵥ (x + y) = x + y
    rw [Matrix.mulVec_add, show D *ᵥ x = x from hx, show D *ᵥ y = y from hy]
  smul_mem' := fun c x hx => by
    change D *ᵥ (c • x) = c • x
    rw [Matrix.mulVec_smul, show D *ᵥ x = x from hx]

/-- The chart of the second factor identifies the two ranges. -/
def listFixedChart {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype A] [DecidableEq A]
    (L : Matrix I I ℂ) (G : Matrix J A ℂ) (hG : Gᴴ * G = 1) :
    listFixed (L ⊗ₖ (G * Gᴴ)) ≃ₗ[ℂ] listFixed (L ⊗ₖ (1 : Matrix A A ℂ)) where
  toFun x := ⟨((1 : Matrix I I ℂ) ⊗ₖ Gᴴ) *ᵥ x.1, by
    have hx : (L ⊗ₖ (G * Gᴴ)) *ᵥ x.1 = x.1 := x.2
    change (L ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ (((1 : Matrix I I ℂ) ⊗ₖ Gᴴ) *ᵥ x.1) =
      ((1 : Matrix I I ℂ) ⊗ₖ Gᴴ) *ᵥ x.1
    conv_rhs => rw [← hx, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, hG, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]⟩
  invFun y := ⟨((1 : Matrix I I ℂ) ⊗ₖ G) *ᵥ y.1, by
    have hy : (L ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ y.1 = y.1 := y.2
    change (L ⊗ₖ (G * Gᴴ)) *ᵥ (((1 : Matrix I I ℂ) ⊗ₖ G) *ᵥ y.1) =
      ((1 : Matrix I I ℂ) ⊗ₖ G) *ᵥ y.1
    conv_rhs => rw [← hy, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hG, Matrix.mul_one]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : (L ⊗ₖ (G * Gᴴ)) *ᵥ x.1 = x.1 := x.2
    change ((1 : Matrix I I ℂ) ⊗ₖ G) *ᵥ (((1 : Matrix I I ℂ) ⊗ₖ Gᴴ) *ᵥ x.1) = x.1
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    conv_lhs => rw [← hx, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_assoc G Gᴴ, ← Matrix.mul_assoc Gᴴ, hG, Matrix.one_mul]
    exact hx
  right_inv y := by
    apply Subtype.ext
    change ((1 : Matrix I I ℂ) ⊗ₖ Gᴴ) *ᵥ (((1 : Matrix I I ℂ) ⊗ₖ G) *ᵥ y.1) = y.1
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hG,
      Matrix.one_kronecker_one, Matrix.one_mulVec]
  map_add' x y := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul _ _ _)

end SymPlGH.Paper.Section15Steps.Corner

