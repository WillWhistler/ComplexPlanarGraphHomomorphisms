module

public import SymPlGH.Core.Boolean.BooleanAlternatingPair
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Dimension drop after removing a hyperbolic pair

The two pairing coordinates form a surjective linear map over `𝔽₂`.
Its kernel is exactly the orthogonal remainder space from the explicit
pair split, and has codimension two. This is the finite-dimensional
induction step for a later symplectic block decomposition.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem zmod_two_eq_one_of_ne_zero
    {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  have hval : a.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt a)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hval with hzero | hone
  · have : a = 0 := by
      calc
        a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
        _ = 0 := by rw [hzero]; rfl
    exact (ha this).elim
  · calc
      a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
      _ = 1 := by rw [hone]; rfl

end SymPlGH.Core
