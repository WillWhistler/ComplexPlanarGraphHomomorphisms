module

public import SymPlGH.Core.FrobeniusRegularMatrixAlgebra

/-!
# The points of the supported regular representation

Evaluation at the unit is a linear equivalence between the
regular operator algebra and the physical points. The
multiplication and inner product are read directly from the
left actions in this equivalence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

omit [DecidableEq X] in
/-- Points fixed by the support projection. -/
def frobeniusSupportedPoints (P : Matrix X X ℂ) : Submodule ℂ (Matrix X Unit ℂ) where
  carrier := {a | P * a = a}
  zero_mem' := Matrix.mul_zero P
  add_mem' := by
    intro a b ha hb
    change P * a = a at ha
    change P * b = b at hb
    change P * (a + b) = a + b
    rw [Matrix.mul_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change P * a = a at ha
    change P * (c • a) = c • a
    rw [Matrix.mul_smul, ha]

variable {m : Matrix X (X × X) ℂ} (P : Matrix X X ℂ) {η : Matrix X Unit ℂ}
variable (E : Matrix X H ℂ) (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)
variable (output : P * m = m)
variable (left_input : m * (P ⊗ₖ (1 : Matrix X X ℂ)) = m)

local notation "A" => frobeniusRegularMatrixAlgebra m E P iso range output left_input

/-- Evaluate a represented endomorphism at the actual Frobenius unit. -/
def frobeniusRegularEval (η : Matrix X Unit ℂ) : A →ₗ[ℂ] frobeniusSupportedPoints P where
  toFun T := ⟨extendSupportedOperator E T * η, by
    change P * (extendSupportedOperator E T * η) = _
    rw [← Matrix.mul_assoc, (extendSupportedOperator_supported E P iso range T).1]⟩
  map_add' U T := by
    apply Subtype.ext
    change extendSupportedOperator E ((U : Matrix H H ℂ) + T) * η = _
    rw [extendSupportedOperator_add, Matrix.add_mul]
    rfl
  map_smul' c T := by
    apply Subtype.ext
    change extendSupportedOperator E (c • (T : Matrix H H ℂ)) * η =
      c • (extendSupportedOperator E T * η)
    rw [extendSupportedOperator_smul, Matrix.smul_mul]

/-- Unit evaluation of an associative supported product identifies
the regular operators with all supported points. -/
def supportedRegularPointEquiv (right_input : m * ((1 : Matrix X X ℂ) ⊗ₖ P) = m)
    (assoc : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m))
    (leftUnit : m * insertLeftUnit η = P) (rightUnit : m * insertRightUnit η = P) :
    A ≃ₗ[ℂ] frobeniusSupportedPoints P := by
  apply LinearEquiv.ofBijective (frobeniusRegularEval P E iso range output left_input η)
  constructor
  · intro U T eq
    have hU : IntertwinesRightProduct m (extendSupportedOperator E U) := U.property
    have hT : IntertwinesRightProduct m (extendSupportedOperator E T) := T.property
    have pointEq : extendSupportedOperator E U * η = extendSupportedOperator E T * η :=
      congrArg Subtype.val eq
    apply Subtype.ext
    apply extendSupportedOperator_injective E iso
    calc
      _ = frobeniusLeftAction m (extendSupportedOperator E U * η) :=
        hU.eq_leftAction leftUnit (extendSupportedOperator_supported E P iso range U).2
      _ = frobeniusLeftAction m (extendSupportedOperator E T * η) := by rw [pointEq]
      _ = _ := (hT.eq_leftAction leftUnit
        (extendSupportedOperator_supported E P iso range T).2).symm
  · intro a
    let L := frobeniusLeftAction m a
    have hL : IntertwinesRightProduct m L := frobeniusLeftAction_intertwines m a assoc
    obtain ⟨lh, rh⟩ := frobeniusLeftAction_supported m a P output right_input
    have recover : extendSupportedOperator E (Eᴴ * L * E) = L :=
      extendSupportedOperator_compress E P L range lh rh
    have mem : Eᴴ * L * E ∈ A := by
      change IntertwinesRightProduct m (extendSupportedOperator E (Eᴴ * L * E))
      rw [recover]
      exact hL
    refine ⟨⟨Eᴴ * L * E, mem⟩, Subtype.ext ?_⟩
    change extendSupportedOperator E (Eᴴ * L * E) * η = (a : Matrix X Unit ℂ)
    rw [recover, frobeniusLeftAction_at_unit m a η P rightUnit]
    exact a.property

/-- The point comparison for a supported special dagger Frobenius product. -/
def frobeniusRegularPointEquiv (right_input : m * ((1 : Matrix X X ℂ) ⊗ₖ P) = m)
    (laws : SpecialDaggerFrobeniusMatrix m η P) : A ≃ₗ[ℂ] frobeniusSupportedPoints P :=
  supportedRegularPointEquiv P E iso range output left_input right_input
    laws.assoc laws.leftUnit laws.rightUnit

/-- The identity operator reads back as the projected unit. -/
theorem frobeniusRegularEval_one :
    (frobeniusRegularEval P E iso range output left_input η (1 : A)).val = P * η := by
  change extendSupportedOperator E 1 * η = _
  rw [extendSupportedOperator_one, range]

/-- Operator multiplication reads back as physical multiplication. -/
theorem supportedRegularEval_mul (leftUnit : m * insertLeftUnit η = P) (T U : A) :
    (frobeniusRegularEval P E iso range output left_input η (T * U)).val =
      frobeniusLeftAction m (frobeniusRegularEval P E iso range output left_input η T).val *
        (frobeniusRegularEval P E iso range output left_input η U).val := by
  change extendSupportedOperator E ((T : Matrix H H ℂ) * U) * η =
    frobeniusLeftAction m (extendSupportedOperator E T * η) * (extendSupportedOperator E U * η)
  have hT : IntertwinesRightProduct m (extendSupportedOperator E T) := T.property
  rw [extendSupportedOperator_mul E iso, Matrix.mul_assoc]
  exact congrArg (fun L => L * (extendSupportedOperator E U * η))
    (hT.eq_leftAction leftUnit (extendSupportedOperator_supported E P iso range T).2)

/-- The inner product of two points is obtained by testing the
product of the first adjoint with the second at the unit. -/
theorem frobeniusRegularEval_pairing (laws : SpecialDaggerFrobeniusMatrix m η P) (T U : A) :
    let TAdj : A := ⟨(T : Matrix H H ℂ)ᴴ,
      frobeniusRegularMatrixAlgebra_adjoint_mem E P iso range output left_input laws T.property⟩
    (frobeniusRegularEval P E iso range output left_input η T).valᴴ *
        (frobeniusRegularEval P E iso range output left_input η U).val =
      ηᴴ * (frobeniusRegularEval P E iso range output left_input η (TAdj * U)).val := by
  change (extendSupportedOperator E T * η)ᴴ * (extendSupportedOperator E U * η) =
    ηᴴ * (extendSupportedOperator E ((T : Matrix H H ℂ)ᴴ * U) * η)
  rw [Matrix.conjTranspose_mul, extendSupportedOperator_mul E iso,
    extendSupportedOperator_adjoint]
  simp only [Matrix.mul_assoc]

end SymPlGH.CopyPartition
