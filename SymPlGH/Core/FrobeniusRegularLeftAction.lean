module

public import SymPlGH.Core.FrobeniusRightAdjoint

/-!
# The left action of a supported Frobenius algebra

The associative product makes every left multiplication an
endomorphism of the right regular module. Evaluating a
supported right-module endomorphism at the unit recovers
the point whose left action it is.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)
local notation "I₀" => (1 : Matrix Unit Unit ℂ)
local notation "I₂" => (I ⊗ₖ I)

/-- Left multiplication by a point of the represented algebra. -/
def frobeniusLeftAction (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ) : Matrix X X ℂ :=
  m * insertLeftUnit a

private def prependPoint {Y : Type*} [DecidableEq Y] (a : Matrix X Unit ℂ) :
    Matrix (X × Y) Y ℂ :=
  (a ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (fun y => ((), y))

private theorem insertLeftUnit_mul_product {Y : Type*} [Fintype Y] [DecidableEq Y]
    (m : Matrix X Y ℂ) (a : Matrix X Unit ℂ) :
    insertLeftUnit a * m = (I ⊗ₖ m) * prependPoint a := by
  let s : X ≃ Unit × X := (Equiv.uniqueProd X Unit).symm
  let t (y : Y) : Unit × Y := ((), y)
  have reindex : (⇑s : X → Unit × X) = fun x => ((), x) := by
    funext x
    exact Equiv.uniqueProd_symm_apply x
  have read : (I₀ ⊗ₖ m).submatrix s t = m := by
    ext i j
    change I₀ () () * m i j = m i j
    rw [show I₀ () () = 1 from rfl, one_mul]
  have step := Matrix.submatrix_mul_equiv (a ⊗ₖ I) (I₀ ⊗ₖ m) id s t
  simp only [read, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    show a * I₀ = a from Matrix.mul_one a] at step
  have next := Matrix.submatrix_mul_equiv (I ⊗ₖ m)
    (a ⊗ₖ (1 : Matrix Y Y ℂ)) id (Equiv.refl (X × Y)) t
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul] at next
  simpa only [insertLeftUnit, prependPoint, reindex, t] using step.trans next.symm

private theorem multiplyFirstPair_mul_prependPoint (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ) :
    multiplyFirstPair m * prependPoint a = frobeniusLeftAction m a ⊗ₖ I := by
  let e := (Equiv.prodAssoc X X X).symm
  let s (x : X) : Unit × X := ((), x)
  let t (xy : X × X) : (Unit × X) × X := (((), xy.1), xy.2)
  have grouped : prependPoint a = ((a ⊗ₖ I) ⊗ₖ I).submatrix e t := by
    unfold prependPoint
    rw [← Matrix.one_kronecker_one]
    ext ⟨i, j, k⟩ ⟨x, y⟩
    change a i () * (I j x * I k y) = (a i () * I j x) * I k y
    exact (mul_assoc _ _ _).symm
  rw [grouped, multiplyFirstPair, Matrix.submatrix_mul_equiv _ _ id e t,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  let F := m * (a ⊗ₖ I)
  have factor := Matrix.submatrix_mul_equiv m (a ⊗ₖ I) id (Equiv.refl (X × X)) s
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at factor
  have read : frobeniusLeftAction m a = F.submatrix id s := factor
  rw [read]
  rfl

/-- Left multiplication is a right-module endomorphism. -/
theorem frobeniusLeftAction_intertwines (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ)
    (assoc : m * multiplyFirstPair m = m * (I ⊗ₖ m)) :
    IntertwinesRightProduct m (frobeniusLeftAction m a) := by
  change (m * insertLeftUnit a) * m = m * (frobeniusLeftAction m a ⊗ₖ I)
  rw [Matrix.mul_assoc m, insertLeftUnit_mul_product, ← Matrix.mul_assoc m,
    ← assoc, Matrix.mul_assoc m, multiplyFirstPair_mul_prependPoint]

/-- Evaluate a right-module endomorphism at the unit to recover
its left multiplication point. -/
theorem IntertwinesRightProduct.eq_leftAction
    {m : Matrix X (X × X) ℂ} {T P : Matrix X X ℂ} {η : Matrix X Unit ℂ}
    (leftUnit : m * insertLeftUnit η = P) (keep : T * P = T)
    (intertwines : IntertwinesRightProduct m T) :
    T = frobeniusLeftAction m (T * η) := by
  change T * m = m * (T ⊗ₖ I) at intertwines
  have insert : (T ⊗ₖ I) * insertLeftUnit η = insertLeftUnit (T * η) := by
    unfold insertLeftUnit
    have read := Matrix.submatrix_mul_equiv (T ⊗ₖ I) (η ⊗ₖ I) id
      (Equiv.refl (X × X)) (fun x : X => ((), x))
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul] using read
  calc
    T = T * (m * insertLeftUnit η) := by rw [leftUnit, keep]
    _ = (T * m) * insertLeftUnit η := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [intertwines, Matrix.mul_assoc, insert]; rfl

/-- The left action evaluated at the right unit is the
original point projected onto the represented space. -/
theorem frobeniusLeftAction_at_unit
    (m : Matrix X (X × X) ℂ) (a η : Matrix X Unit ℂ) (P : Matrix X X ℂ)
    (rightUnit : m * insertRightUnit η = P) :
    frobeniusLeftAction m a * η = P * a := by
  have swap : insertLeftUnit a * η = insertRightUnit η * a := by
    ext ⟨x, y⟩ u
    cases u
    have left : (insertLeftUnit a * η) (x, y) () = a x () * η y () := by
      change (∑ i : X, (a x () * I y i) * η i ()) = _
      rw [Finset.sum_eq_single y]
      · simp
      · intro i _ off
        simp [Ne.symm off]
      · simp
    have right : (insertRightUnit η * a) (x, y) () = a x () * η y () := by
      change (∑ i : X, (I x i * η y ()) * a i ()) = _
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro i _ off
        simp [Ne.symm off]
      · simp
    exact left.trans right.symm
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc m, swap, ← Matrix.mul_assoc m, rightUnit]

/-- Left actions keep both sides of the support when the
product takes values in the support and absorbs its right input. -/
theorem frobeniusLeftAction_supported (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ)
    (P : Matrix X X ℂ) (output : P * m = m) (input : m * (I ⊗ₖ P) = m) :
    P * frobeniusLeftAction m a = frobeniusLeftAction m a ∧
      frobeniusLeftAction m a * P = frobeniusLeftAction m a := by
  constructor
  · unfold frobeniusLeftAction
    rw [← Matrix.mul_assoc, output]
  · unfold frobeniusLeftAction
    rw [Matrix.mul_assoc, insertLeftUnit_mul_product, ← Matrix.mul_assoc m, input]
    rfl

end SymPlGH.CopyPartition
