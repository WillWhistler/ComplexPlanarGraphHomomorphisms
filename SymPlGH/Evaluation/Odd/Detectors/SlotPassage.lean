module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The passage through a supported slot line (Section 15)

See Section 15.

Coordinates: `r : X ⊗ T → T ⊗ X` unitary, `u : L → T` an isometry (`u^* u = 1`, `L` the
supported line `h L_g`) with range projection `J = u u^*`, and the projection rule
`r (1 ⊗ J) = (J ⊗ 1) r`. Then `t = (u^* ⊗ 1) r (1 ⊗ u)`:

* `slotPassage_intertwines`: `r (1 ⊗ u) = (u ⊗ 1) t`;
* `slotPassage_unitary_left`, `slotPassage_unitary_right`: `t^* t = 1` and `t t^* = 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open Matrix
open scoped Kronecker

variable {X T L : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype L]
  [DecidableEq L]

variable {r : Matrix (T × X) (X × T) ℂ} {u : Matrix T L ℂ}

/-- `(1 ⊗ₖ P) * (1 ⊗ₖ Q) = 1 ⊗ₖ (P * Q)`. -/
theorem one_kronecker_mul_one_kronecker {A : Type} [Fintype A] {B C : Type} (P : Matrix A B ℂ)
    (Q : Matrix B C ℂ) [Fintype B] :
    ((1 : Matrix X X ℂ) ⊗ₖ P) * ((1 : Matrix X X ℂ) ⊗ₖ Q) = (1 : Matrix X X ℂ) ⊗ₖ (P * Q) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- `(P ⊗ₖ 1) * (Q ⊗ₖ 1) = (P * Q) ⊗ₖ 1`. -/
theorem kronecker_one_mul_kronecker_one {A B C : Type} [Fintype B] (P : Matrix A B ℂ)
    (Q : Matrix B C ℂ) :
    (P ⊗ₖ (1 : Matrix X X ℂ)) * (Q ⊗ₖ (1 : Matrix X X ℂ)) = (P * Q) ⊗ₖ (1 : Matrix X X ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Detectors
