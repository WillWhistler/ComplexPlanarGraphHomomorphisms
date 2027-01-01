module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Fintype.Prod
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
# The opening map from supported copies of the regular algebra

Each slot duplicates the regular algebra into its own supported
summand. The adjoints of these duplications, placed in rows,
give the chart whose domain and range projections are the two
support projections of the opening.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {I V W K : Type*} [Fintype I] [Fintype V] [Fintype W] [Ring K] [StarRing K]

/-- Stack the adjoints of the slot duplications as the rows of the
regular opening chart. -/
def regularSlotOpeningMatrix (copy : I → Matrix V W K) : Matrix (I × W) V K :=
  fun iw v => star (copy iw.1 v iw.2)

omit [Fintype V] in
/-- The chart's domain projection is the sum of the ranges of
the slot duplications. -/
theorem regularSlotOpeningMatrix_adjoint_mul (copy : I → Matrix V W K) :
    (regularSlotOpeningMatrix copy)ᴴ * regularSlotOpeningMatrix copy =
      ∑ i : I, copy i * (copy i)ᴴ := by
  ext v v'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, regularSlotOpeningMatrix, star_star,
    Matrix.sum_apply]
  rw [Fintype.sum_prod_type]

omit [Fintype I] in
/-- Distinct slots have orthogonal ranges if their range
projections annihilate each other. -/
theorem copy_adjoint_mul_eq_zero_of_disjoint (copy : I → Matrix V W K)
    (partialIsometry : ∀ i, copy i * (copy i)ᴴ * copy i = copy i)
    {i j : I}
    (disjoint : (copy i * (copy i)ᴴ) * (copy j * (copy j)ᴴ) = 0) :
    (copy i)ᴴ * copy j = 0 := by
  have self : (copy i)ᴴ * (copy i * (copy i)ᴴ) = (copy i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (partialIsometry i)
  calc
    (copy i)ᴴ * copy j =
        (copy i)ᴴ * ((copy i * (copy i)ᴴ) * (copy j * (copy j)ᴴ)) * copy j := by
      rw [← Matrix.mul_assoc (copy i)ᴴ, self, Matrix.mul_assoc, partialIsometry j]
    _ = 0 := by rw [disjoint, Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype I] in
/-- The chart has one copy of the base projection on each output
slot when the duplications have the required initial projection
and orthogonal ranges. -/
theorem regularSlotOpeningMatrix_mul_adjoint (copy : I → Matrix V W K) (base : Matrix W W K)
    (initial : ∀ i, (copy i)ᴴ * copy i = base)
    (partialIsometry : ∀ i, copy i * (copy i)ᴴ * copy i = copy i)
    (disjoint : ∀ i j, i ≠ j → (copy i * (copy i)ᴴ) * (copy j * (copy j)ᴴ) = 0) :
    regularSlotOpeningMatrix copy * (regularSlotOpeningMatrix copy)ᴴ =
      fun x y => if x.1 = y.1 then base x.2 y.2 else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, regularSlotOpeningMatrix, star_star]
  change ((copy i)ᴴ * copy j) a b = if i = j then base a b else 0
  by_cases h : i = j
  · subst j
    rw [initial, ite_eq_left rfl]
  · rw [copy_adjoint_mul_eq_zero_of_disjoint copy partialIsometry (disjoint i j h), ite_eq_right h]
    rfl

/-- The opening chart is a partial isometry between the original
supported space and a copy of the base supported space at each slot. -/
theorem regularSlotOpeningMatrix_projections (copy : I → Matrix V W K)
    (base : Matrix W W K) (carrier : Matrix V V K)
    (initial : ∀ i, (copy i)ᴴ * copy i = base)
    (keepsBase : ∀ i, copy i * base = copy i)
    (disjoint : ∀ i j, i ≠ j → (copy i * (copy i)ᴴ) * (copy j * (copy j)ᴴ) = 0)
    (exhausts : ∑ i : I, copy i * (copy i)ᴴ = carrier) :
    (regularSlotOpeningMatrix copy)ᴴ * regularSlotOpeningMatrix copy = carrier ∧
      regularSlotOpeningMatrix copy * (regularSlotOpeningMatrix copy)ᴴ =
        fun x y => if x.1 = y.1 then base x.2 y.2 else 0 := by
  refine ⟨(regularSlotOpeningMatrix_adjoint_mul copy).trans exhausts, ?_⟩
  apply regularSlotOpeningMatrix_mul_adjoint copy base initial ?_ disjoint
  intro i
  rw [Matrix.mul_assoc, initial, keepsBase]

end SymPlGH.CopyPartition
