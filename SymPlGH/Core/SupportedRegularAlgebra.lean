module

public import SymPlGH.Core.FrobeniusRegularPointRepresentation
public import SymPlGH.Core.Matrix.MatrixColumnTensor

/-!
# The regular algebra of a supported unital product

An associative product and two unit laws suffice for the
faithful regular algebra. The stronger adjoint conditions
can be used when available for the separate splitting theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The matrix data of a unital associative algebra on a supported
space, including the two input projection equations. -/
structure SupportedUnitalProduct (P : Matrix I I ℂ)
    (m : Matrix I (I × I) ℂ) (η : Matrix I Unit ℂ) : Prop where
  output : P * m = m
  left_input : m * (P ⊗ₖ (1 : Matrix I I ℂ)) = m
  right_input : m * ((1 : Matrix I I ℂ) ⊗ₖ P) = m
  unitSupport : P * η = η
  leftUnit : m * insertLeftUnit η = P
  rightUnit : m * insertRightUnit η = P
  assoc : m * multiplyFirstPair m = m * ((1 : Matrix I I ℂ) ⊗ₖ m)

variable {P : Matrix I I ℂ} {m : Matrix I (I × I) ℂ} {η : Matrix I Unit ℂ}
variable (laws : SupportedUnitalProduct P m η)
variable (E : Matrix I J ℂ) (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)

/-- The supported regular algebra, with the identity on its
compressed carrier given by the ordinary matrix identity. -/
abbrev SupportedRegularAlgebra : Subalgebra ℂ (Matrix J J ℂ) :=
  frobeniusRegularMatrixAlgebra m E P iso range laws.output laws.left_input

local notation "A" => SupportedRegularAlgebra laws E iso range

/-- Evaluate a regular operator at the unit to recover its point. -/
def SupportedUnitalProduct.pointChart : A ≃ₗ[ℂ] frobeniusSupportedPoints P :=
  supportedRegularPointEquiv P E iso range laws.output laws.left_input laws.right_input
    laws.assoc laws.leftUnit laws.rightUnit

local notation "point" => SupportedUnitalProduct.pointChart laws E iso range

/-- The identity operator corresponds to the supported unit. -/
theorem SupportedUnitalProduct.pointChart_one : (point (1 : A)).val = η :=
  (frobeniusRegularEval_one (η := η) P E iso range laws.output laws.left_input).trans laws.unitSupport

/-- In the point chart the regular operators multiply by the
original supported product. -/
theorem SupportedUnitalProduct.pointChart_mul (a b : A) :
    (point (a * b)).val = m * columnTensor (point a).val (point b).val := by
  calc
    _ = frobeniusLeftAction m (point a).val * (point b).val :=
      supportedRegularEval_mul P E iso range laws.output laws.left_input laws.leftUnit a b
    _ = _ := by rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]

end SymPlGH.CopyPartition
