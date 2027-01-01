/-
Adapted from `planar-homomorphisms-lean/PlanarHom/RectangularBipartiteBlock.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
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
# Literal finite bipartite block

The paper defines A_V = (0 V; Vᵀ 0) on printed pages 58–59, with the
two parts disjoint labelled copies of [p] and [s]. The indices use the
first p and last s positions through the standard `finSumFinEquiv` chart.
The entry and symmetry lemmas describe this block matrix directly.
-/

@[expose] public section

namespace PlanarHom.RectangularSourceNormSimulation

variable {p s : ℕ} {R : Type*} [Zero R]

def block (C : Matrix (Fin p) (Fin s) R) :
    Matrix (Fin (p + s)) (Fin (p + s)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 C C.transpose 0)

@[simp] theorem block_left_left (C : Matrix (Fin p) (Fin s) R) (i j : Fin p) :
    block C (Fin.castAdd s i) (Fin.castAdd s j) = 0 := by
  simp [block]

@[simp] theorem block_left_right (C : Matrix (Fin p) (Fin s) R)
    (i : Fin p) (j : Fin s) :
    block C (Fin.castAdd s i) (Fin.natAdd p j) = C i j := by
  simp [block]

@[simp] theorem block_right_left (C : Matrix (Fin p) (Fin s) R)
    (i : Fin s) (j : Fin p) :
    block C (Fin.natAdd p i) (Fin.castAdd s j) = C j i := by
  simp [block]

@[simp] theorem block_right_right (C : Matrix (Fin p) (Fin s) R) (i j : Fin s) :
    block C (Fin.natAdd p i) (Fin.natAdd p j) = 0 := by
  simp [block]

theorem block_symm (C : Matrix (Fin p) (Fin s) R) :
    ∀ i j, block C i j = block C j i := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

end PlanarHom.RectangularSourceNormSimulation
