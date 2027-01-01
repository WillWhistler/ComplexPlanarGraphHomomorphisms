module

public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Independent inclusions of a pair of ordinary codes

The ordered product inclusion draws one coordinate from each
code. Congruence by this fixed inclusion transfers a finite
bank from its supported basis to the ambient record.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical BigOperators

variable {Colour A B V : Type} [Fintype Colour] [Fintype A] [Fintype B]

/-- The first code reads the first physical port, and the second
code reads the second physical port. -/
def supportPairInclusion (J : Matrix Colour A ℂ) (K : Matrix Colour B ℂ) :
    Matrix (Fin 2 → Colour) (A × B) ℂ :=
  Matrix.of fun x col => J (x 0) col.1 * K (x 1) col.2

variable {X W : Type} [Fintype X] [Fintype W]

/-- Inclusion of both exterior arguments of a code tensor. -/
def supportCongruence (J : Matrix X W ℂ) : Matrix W W ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun T := J * T * Jᴴ
  map_add' T U := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' c T := by simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]

end SymPlGH.TwoSorted
