module

public import SymPlGH.Core.RectangularCornerBalance

/-!
# Multiplication is an equivalence on balanced matrix corners

A distinguished middle coordinate factors every outer matrix
unit into a left and a right unit. The balancing relations
move every other middle coordinate to that one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical TensorProduct

variable {F U V W : Type*} [Field F] [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq V] [DecidableEq W]

local notation "L" => Matrix U V F
local notation "R" => Matrix V W F
local notation "T" => (L ⊗[F] R)
local notation "D" => matrixCornerBalance (F := F) (U := U) (V := V) (W := W)
local notation "Q" => BalancedMatrixCorner F U V W

/-- Factor each outer matrix unit through a fixed middle index. -/
def matrixCornerMultiplyInverse (anchor : V) : Matrix U W F →ₗ[F] Q :=
  Matrix.liftLinear F fun u w =>
    (LinearMap.id : F →ₗ[F] F).smulRight
      (matrixCornerTmul (Matrix.single u anchor (1 : F)) (Matrix.single anchor w 1))

/-- The inverse corner multiplication sends the matrix unit `single u w value` to `value` times the
    corner tensor of `single u anchor 1` and `single anchor w 1`. -/
theorem matrixCornerMultiplyInverse_single (anchor : V) (u : U) (w : W) (value : F) :
    matrixCornerMultiplyInverse anchor (Matrix.single u w value) =
      value • matrixCornerTmul (Matrix.single u anchor (1 : F)) (Matrix.single anchor w 1) := by
  rw [matrixCornerMultiplyInverse, Matrix.liftLinear_single]
  rfl

theorem matrixCornerFactor_product (anchor : V) :
    (matrixCornerMultiply (U := U) (V := V) (W := W) (F := F)).comp
      (matrixCornerMultiplyInverse anchor) = LinearMap.id := by
  apply Matrix.ext_linearMap
  intro u w
  apply LinearMap.ext
  intro value
  change matrixCornerMultiply (matrixCornerMultiplyInverse anchor (Matrix.single u w value)) =
    Matrix.single u w value
  rw [matrixCornerMultiplyInverse_single, map_smul, matrixCornerMultiply_tmul,
    Matrix.single_mul_single_same, mul_one, Matrix.smul_single, smul_eq_mul, mul_one]

omit [Fintype U] [Fintype W] in
private theorem matrixCornerFactor_basisTensor (anchor : V) (u : U) (a b : V) (w : W) (s t : F) :
    matrixCornerTmul (Matrix.single u a s) (Matrix.single b w t) =
      if a = b then (s * t) • matrixCornerTmul (Matrix.single u anchor (1 : F))
        (Matrix.single anchor w 1) else 0 := by
  have slide := matrixCornerTmul_balance (Matrix.single u anchor s) (Matrix.single anchor a (1 : F))
    (Matrix.single b w t)
  rw [Matrix.single_mul_single_same, mul_one] at slide
  rw [slide]
  by_cases equal : a = b
  · subst b
    rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
    have left : Matrix.single u anchor s = s • Matrix.single u anchor (1 : F) := by simp
    have right : Matrix.single anchor w t = t • Matrix.single anchor w (1 : F) := by simp
    unfold matrixCornerTmul
    rw [left, right, TensorProduct.smul_tmul_smul, map_smul]
  · rw [Matrix.single_mul_single_of_ne (1 : F) anchor a b equal, ite_eq_right equal]
    simp [matrixCornerTmul]

theorem matrixCornerFactor_quotient (anchor : V) :
    ((matrixCornerMultiplyInverse anchor).comp (matrixCornerMultiply : Q →ₗ[F] Matrix U W F)).comp
      (Submodule.mkQ D) = Submodule.mkQ D := by
  apply TensorProduct.ext
  apply Matrix.ext_linearMap
  intro u a
  apply LinearMap.ext
  intro s
  apply Matrix.ext_linearMap
  intro b w
  apply LinearMap.ext
  intro t
  change matrixCornerMultiplyInverse anchor
    (matrixCornerMultiply (matrixCornerTmul (Matrix.single u a s) (Matrix.single b w t))) =
    matrixCornerTmul (Matrix.single u a s) (Matrix.single b w t)
  rw [matrixCornerMultiply_tmul, matrixCornerFactor_basisTensor anchor]
  by_cases equal : a = b
  · subst b
    rw [Matrix.single_mul_single_same, matrixCornerMultiplyInverse_single, ite_eq_left rfl]
  · rw [Matrix.single_mul_single_of_ne s u a b equal, ite_eq_right equal, map_zero]

/-- Multiplication over the shared matrix algebra is a linear
equivalence of the two balanced corners with the outer corner. -/
def matrixCornerMultiplicationEquiv (anchor : V) : Q ≃ₗ[F] Matrix U W F :=
  { (matrixCornerMultiply : Q →ₗ[F] Matrix U W F) with
    invFun := matrixCornerMultiplyInverse anchor
    left_inv := fun x => by
      obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective D x
      exact LinearMap.congr_fun (matrixCornerFactor_quotient anchor) t
    right_inv := LinearMap.congr_fun (matrixCornerFactor_product anchor) }

/-- The corner multiplication equivalence sends the corner tensor of `A` and `B` to the product `A
    * B`. -/
@[simp]
theorem matrixCornerMultiplicationEquiv_tmul (anchor : V) (A : L) (B : R) :
    matrixCornerMultiplicationEquiv anchor (matrixCornerTmul A B) = A * B :=
  matrixCornerMultiply_tmul A B

end SymPlGH.CopyPartition
