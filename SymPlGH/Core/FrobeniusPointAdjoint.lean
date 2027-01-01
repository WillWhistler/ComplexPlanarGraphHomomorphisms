module

public import SymPlGH.Core.FrobeniusRegularLeftAction

/-!
# Adjoint on the supported Frobenius points

The adjoint of a left multiplication is itself a left
multiplication. Evaluating at the unit reads the
corresponding adjoint point and proves its involution law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)

variable {m : Matrix X (X × X) ℂ} {P : Matrix X X ℂ} {η : Matrix X Unit ℂ}

/-- The adjoint point is the operator adjoint of left multiplication,
evaluated at the unit. -/
def frobeniusPointAdjoint (m : Matrix X (X × X) ℂ) (η a : Matrix X Unit ℂ) :
    Matrix X Unit ℂ :=
  (frobeniusLeftAction m a)ᴴ * η

private theorem frobeniusLeftAction_adjoint_intertwines (a : Matrix X Unit ℂ)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (adj : Pᴴ = P) (output : P * m = m)
    (left : m * (P ⊗ₖ I) = m) (right : m * (I ⊗ₖ P) = m) :
    IntertwinesRightProduct m (frobeniusLeftAction m a)ᴴ :=
  (frobeniusLeftAction_intertwines m a laws.assoc).adjoint laws adj left
    (frobeniusLeftAction_supported m a P output right).2

/-- The adjoint point acts by the adjoint of the original
point's left multiplication. -/
theorem frobeniusLeftAction_adjoint_point (a : Matrix X Unit ℂ)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (adj : Pᴴ = P) (output : P * m = m)
    (left : m * (P ⊗ₖ I) = m) (right : m * (I ⊗ₖ P) = m) :
    frobeniusLeftAction m (frobeniusPointAdjoint m η a) = (frobeniusLeftAction m a)ᴴ := by
  have keep : (frobeniusLeftAction m a)ᴴ * P = (frobeniusLeftAction m a)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, adj] using
      congrArg Matrix.conjTranspose (frobeniusLeftAction_supported m a P output right).1
  exact ((frobeniusLeftAction_adjoint_intertwines a laws adj output left right).eq_leftAction
    laws.leftUnit keep).symm

/-- Taking the point adjoint twice is the support projection. -/
theorem frobeniusPointAdjoint_double (a : Matrix X Unit ℂ)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (adj : Pᴴ = P) (output : P * m = m)
    (left : m * (P ⊗ₖ I) = m) (right : m * (I ⊗ₖ P) = m) :
    frobeniusPointAdjoint m η (frobeniusPointAdjoint m η a) = P * a := by
  change (frobeniusLeftAction m (frobeniusPointAdjoint m η a))ᴴ * η = P * a
  rw [frobeniusLeftAction_adjoint_point a laws adj output left right,
    Matrix.conjTranspose_conjTranspose, frobeniusLeftAction_at_unit m a η P laws.rightUnit]

/-- A left multiplication acts on the first output of the
adjoint of the Frobenius product. -/
theorem frobeniusLeftAction_pull_comultiplication (a : Matrix X Unit ℂ)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (adj : Pᴴ = P) (output : P * m = m)
    (left : m * (P ⊗ₖ I) = m) (right : m * (I ⊗ₖ P) = m) :
    mᴴ * frobeniusLeftAction m a = (frobeniusLeftAction m a ⊗ₖ I) * mᴴ := by
  have move := frobeniusLeftAction_adjoint_intertwines a laws adj output left right
  change (frobeniusLeftAction m a)ᴴ * m = m * ((frobeniusLeftAction m a)ᴴ ⊗ₖ I) at move
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose move

end SymPlGH.CopyPartition
