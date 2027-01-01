module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
# Cap sums after dividing by a top component projection

A rank-one projector on a Gram support component has one
unit phase on each row. Dividing the rectangular table by
its live projected table gives column sum equal to the
size of the component. Uniform repeated classes divide that
sum and the component size by the same factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix BigOperators

variable {K X Y : Type} [Field K] [CharZero K] [Fintype X]

/-- For a Gram component projection `P`, summing `A x y / (P * A) x y` over `x` gives the number of
    rows. -/
theorem gramComponent_normalized_cap [Nonempty X]
    (A : Matrix X Y K) (P : Matrix X X K) (phase : X → Kˣ)
    (read : ∀ x z, P x z = (phase x : K) / ((Fintype.card X : K) * (phase z : K)))
    (support : ∀ x y, (P * A) x y ≠ 0) (y : Y) :
    (∑ x : X, A x y / (P * A) x y) = (Fintype.card X : K) := by
  let size : K := Fintype.card X
  let a := ∑ z : X, A z y / (phase z : K)
  have projected (x : X) : (P * A) x y = (phase x : K) * (a / size) := by
    rw [Matrix.mul_apply]
    simp only [a, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [read, div_eq_mul_inv, mul_inv_rev]
    ring
  have live : a / size ≠ 0 := by
    let x : X := Classical.choice inferInstance
    intro h
    exact support x y (by rw [projected, h, mul_zero])
  simp only [projected, div_mul_eq_div_div]
  have pullScale : (∑ x : X, (A x y / (phase x : K)) / (a / size)) = a / (a / size) := by
    simp only [a, div_eq_mul_inv, Finset.sum_mul]
  rw [pullScale]
  change a / (a / size) = size
  exact div_div_cancel₀ (fun h => live (by rw [h, zero_div]))

end SymPlGH.TwoSorted
