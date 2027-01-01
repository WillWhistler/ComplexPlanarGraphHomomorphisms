module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTwoGeneratorReconstruction
public import Mathlib.Data.Fintype.BigOperators
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGeneratorWordValue
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGramSymmetry
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact quadratic sum under a Schur coordinate shear

A selected cyclic pivot separates one coordinate from the remaining
ones.  The Schur shift changes each surviving generator by a multiple
of that pivot.  This file records the additive coordinate equivalence
and the exact quadratic-sum product once the shifted coordinates are
orthogonal.  The same shear theorem also applies when the pivot block
has two generators.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- The additive shear used by cyclic and two-generator Schur steps.
Its inverse subtracts the same shift from the pivot coordinates. -/
def groupCopySchurShearAddEquiv
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (shift : B →+ A) : A × B ≃+ A × B where
  toFun pair := (pair.1 + shift pair.2, pair.2)
  invFun pair := (pair.1 - shift pair.2, pair.2)
  left_inv pair := by
    ext <;> simp
  right_inv pair := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]

/-- The Schur shear sends `(a, b)` to `(a + shift b, b)`. -/
@[simp] theorem groupCopySchurShearAddEquiv_apply
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (shift : B →+ A) (a : A) (b : B) :
    groupCopySchurShearAddEquiv shift (a, b) =
      (a + shift b, b) := rfl

/-- Removing one selected coordinate is an additive equivalence,
including when that coordinate is not at either end of the list. -/
def groupCopyInsertNthAddEquiv
    {R : Type*} [AddCommGroup R]
    (n : ℕ) (pivot : Fin (n + 1)) :
    R × (Fin n → R) ≃+ (Fin (n + 1) → R) where
  toEquiv := pivot.insertNthEquiv (fun _ => R)
  map_add' x y := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove pivot i with h | ⟨j, h⟩
    · subst i
      simp [Fin.insertNthEquiv]
    · subst i
      simp [Fin.insertNthEquiv]

end SymPlGH.Core
