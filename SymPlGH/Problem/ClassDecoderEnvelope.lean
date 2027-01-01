module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Field class decoders and coisometric envelopes

A decoder sends the basis vector for a colour to a weighted class
basis vector under its adjoint. Joining decoders by the coordinate
product refines their class partitions. The joint decoder is
coisometric up to its diagonal scalar exactly when those classes
separate colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Matrix

/-- The decoder for a single weighted partition. -/
def classDecoder {C A K : Type*} [DecidableEq A] [Zero K]
    (label : C → A) (weight : C → K) : Matrix C A K :=
  fun c a => if label c = a then weight c else 0

/-- Within each class the Gram is the outer product of its weights.
Different classes are orthogonal. -/
theorem classDecoder_gram_apply {C A K : Type*} [DecidableEq A] [Fintype A]
    [CommSemiring K] [StarRing K] (label : C → A) (weight : C → K) (c c' : C) :
    (classDecoder label weight * (classDecoder label weight)ᴴ) c c' =
      if label c = label c' then weight c * star (weight c') else 0 := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ a : A, if label c = a then weight c * star (classDecoder label weight c' a)
          else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : label c = a <;> simp [classDecoder, ha]
    _ = _ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases h : label c = label c' <;> simp [classDecoder, h, eq_comm]

/-- The matrix of a product of row maps followed by coordinate
multiplication on their common output. -/
def productDecoder {I C K : Type*} {X : I → Type*} [Fintype I] [CommMonoid K]
    (decoder : ∀ i, Matrix C (X i) K) : Matrix C ((i : I) → X i) K :=
  fun c x => ∏ i, decoder i c (x i)

variable {I C K : Type*} {A : I → Type*}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable [DecidableEq C] [Field K] [StarRing K]

end SymPlGH.Envelope
