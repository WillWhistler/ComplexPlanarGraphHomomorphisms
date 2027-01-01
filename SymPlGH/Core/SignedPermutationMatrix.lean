module

public import Mathlib.Data.Matrix.Mul
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Weighted permutation matrices

Rows record the new coordinate and its weight. The product follows
the two coordinate reads in order and multiplies their weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Matrix

variable {I K : Type} [DecidableEq I] [CommRing K]

/-- The matrix that reads one prescribed coordinate in each row. -/
def signedPermutationMatrix (f : I → I) (a : I → K) : Matrix I I K :=
  fun i j => if j = f i then a i else 0

/-- The weighted permutation matrix of the identity is the diagonal matrix of the weights. -/
theorem signedPermutationMatrix_id (a : I → K) :
    signedPermutationMatrix id a = Matrix.diagonal a := by
  ext i j
  simp [signedPermutationMatrix, Matrix.diagonal_apply, eq_comm]

/-- Negating the weights negates the weighted permutation matrix. -/
theorem signedPermutationMatrix_neg (f : I → I) (a : I → K) :
    signedPermutationMatrix f (-a) = -(signedPermutationMatrix f a) := by
  ext i j
  by_cases h : j = f i <;> simp [signedPermutationMatrix, h]

variable [Fintype I]

/-- Weighted permutation matrices multiply by composing the maps and multiplying the weights. -/
theorem signedPermutationMatrix_mul (f g : I → I) (a b : I → K) :
    signedPermutationMatrix f a * signedPermutationMatrix g b =
      signedPermutationMatrix (g ∘ f) (fun i => a i * b (f i)) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (f i)]
  · by_cases h : j = g (f i) <;> simp [signedPermutationMatrix, h]
  · intro k h
    simp [signedPermutationMatrix, h]

/-- A weighted permutation matrix sends `v` to `i ↦ a i * v (f i)`. -/
theorem signedPermutationMatrix_mulVec (f : I → I) (a v : I → K) (i : I) :
    (signedPermutationMatrix f a *ᵥ v) i = a i * v (f i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (f i)]
  · simp [signedPermutationMatrix]
  · intro k h
    simp [signedPermutationMatrix, h]

end SymPlGH.Core
