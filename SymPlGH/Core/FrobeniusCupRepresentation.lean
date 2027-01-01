module

public import SymPlGH.Core.FrobeniusPointAdjoint

/-!
# The supported Frobenius cup as a matrix

The adjoint of left multiplication contracts the first leg
of the cup against the conjugate of the input point. This
represents the point adjoint by a square matrix followed
by entrywise conjugation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)

local notation "I" => (1 : Matrix X X ℂ)
local notation "c" => (mᴴ * η)

/-- The matrix of contraction against the first leg of the cup. -/
def frobeniusCupMatrix : Matrix X X ℂ :=
  Matrix.of fun i j => c (j, i) ()

/-- Reading an adjoint point is matrix multiplication with
the cup against the entrywise conjugate point. -/
theorem frobeniusPointAdjoint_eq_cup (a : Matrix X Unit ℂ) :
    frobeniusPointAdjoint m η a = frobeniusCupMatrix m η * a.map star := by
  unfold frobeniusPointAdjoint frobeniusLeftAction
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  ext i j
  cases j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single i]
  · change star (a k () * I i i) * c (k, i) () = c (k, i) () * star (a k ())
    simp [mul_comm]
  · intro l _ different
    change star (a k () * I l i) * c (k, l) () = 0
    simp [different]
  · simp

/-- The cup implements an antilinear map which squares to the
physical support projection. -/
theorem frobeniusCupMatrix_mul_conjugate {P : Matrix X X ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (adj : Pᴴ = P) (output : P * m = m)
    (left : m * (P ⊗ₖ I) = m) (right : m * (I ⊗ₖ P) = m) :
    frobeniusCupMatrix m η * (frobeniusCupMatrix m η).map star = P := by
  let D := frobeniusCupMatrix m η
  let a (j : X) : Matrix X Unit ℂ := Matrix.single j () 1
  ext i j
  have atPoint := frobeniusPointAdjoint_double (a j) laws adj output left right
  rw [frobeniusPointAdjoint_eq_cup, frobeniusPointAdjoint_eq_cup] at atPoint
  change D * (D * (a j).map (starRingEnd ℂ)).map (starRingEnd ℂ) = P * a j at atPoint
  have read : ((a j).map (starRingEnd ℂ)).map (starRingEnd ℂ) = a j := by
    ext k u
    exact star_star (a j k u)
  rw [Matrix.map_mul, read, ← Matrix.mul_assoc] at atPoint
  have eq := congrArg (fun M : Matrix X Unit ℂ => M i ()) atPoint
  change ((D * D.map star) * Matrix.single j () (1 : ℂ)) i () =
    (P * Matrix.single j () (1 : ℂ)) i () at eq
  simpa [Matrix.mul_single_apply_same] using eq

omit [DecidableEq X] in
/-- The cup has squared Hilbert–Schmidt norm equal to the
squared norm of the unit. -/
theorem frobeniusCupMatrix_normSq {P : Matrix X X ℂ}
    (special : m * mᴴ = P) (keep : P * η = η) :
    ((frobeniusCupMatrix m η)ᴴ * frobeniusCupMatrix m η).trace = (ηᴴ * η) () () := by
  have capCup : cᴴ * c = ηᴴ * η := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (ηᴴ) m, ← Matrix.mul_assoc m, special, keep]
  rw [← capCup]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobeniusCupMatrix, Matrix.of_apply, Fintype.sum_prod_type]

end SymPlGH.CopyPartition
