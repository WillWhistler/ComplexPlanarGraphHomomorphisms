module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Peel
public import Mathlib.Tactic.TypeStar

/-!
# Nonzero eigenspaces of rectangular products

The reverse factor maps an eigenspace of AB to that of BA.
At a nonzero eigenvalue the forward factor divided by the
eigenvalue gives its inverse.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Module.End
open scoped Classical

variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

def switchProductEigenvectors (A : Matrix X Y K) (B : Matrix Y X K) (eigenvalue : K) :
    eigenspace (Matrix.toLin' (A * B)) eigenvalue →ₗ[K] eigenspace (Matrix.toLin' (B * A)) eigenvalue where
  toFun v := ⟨B.mulVec v.val, by
    have eigen := mem_eigenspace_iff.mp v.property
    rw [Matrix.toLin'_apply] at eigen
    apply mem_eigenspace_iff.mpr
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec (B.mulVec v.val) B A,
      Matrix.mulVec_mulVec v.val A B, eigen, Matrix.mulVec_smul]⟩
  map_add' v w := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' a v := Subtype.ext (Matrix.mulVec_smul _ _ _)

theorem switchProductEigenvectors_twice (A : Matrix X Y K) (B : Matrix Y X K) (eigenvalue : K)
    (v : eigenspace (Matrix.toLin' (A * B)) eigenvalue) :
    switchProductEigenvectors B A eigenvalue (switchProductEigenvectors A B eigenvalue v) = eigenvalue • v := by
  have eigen := mem_eigenspace_iff.mp v.property
  rw [Matrix.toLin'_apply] at eigen
  apply Subtype.ext
  change A.mulVec (B.mulVec v.val) = eigenvalue • v.val
  rwa [Matrix.mulVec_mulVec]

/-- Rectangular products have equal multiplicities at every
nonzero eigenvalue whenever they are diagonalizable. The linear
equivalence of their eigenspaces needs no diagonalizability. -/
def rectangularProductEigenspacesEquiv (A : Matrix X Y K) (B : Matrix Y X K)
    (eigenvalue : K) (live : eigenvalue ≠ 0) :
    eigenspace (Matrix.toLin' (A * B)) eigenvalue ≃ₗ[K] eigenspace (Matrix.toLin' (B * A)) eigenvalue :=
  LinearEquiv.ofLinearMap (switchProductEigenvectors A B eigenvalue) (eigenvalue⁻¹ • switchProductEigenvectors B A eigenvalue)
    (by
      apply LinearMap.ext
      intro v
      change switchProductEigenvectors A B eigenvalue (eigenvalue⁻¹ • switchProductEigenvectors B A eigenvalue v) = v
      rw [map_smul, switchProductEigenvectors_twice, smul_smul, inv_mul_cancel₀ live, one_smul])
    (by
      apply LinearMap.ext
      intro v
      change eigenvalue⁻¹ • switchProductEigenvectors B A eigenvalue (switchProductEigenvectors A B eigenvalue v) = v
      rw [switchProductEigenvectors_twice, smul_smul, inv_mul_cancel₀ live, one_smul])

/-- The eigenspace equivalence acts by `B`. -/
@[simp] theorem rectangularProductEigenspacesEquiv_value
    (A : Matrix X Y K) (B : Matrix Y X K) (eigenvalue : K) (live : eigenvalue ≠ 0)
    (v : eigenspace (Matrix.toLin' (A * B)) eigenvalue) :
    (rectangularProductEigenspacesEquiv A B eigenvalue live v).val = B.mulVec v.val := rfl

/-- The products `A B` and `B A` have the same nonzero eigenvalues. -/
theorem exists_rectangularProductEigenvector_iff
    (A : Matrix X Y K) (B : Matrix Y X K) (value : K) (nonzero : value ≠ 0) :
    (∃ u : X → K, u ≠ 0 ∧ (A * B).mulVec u = value • u) ↔
      ∃ v : Y → K, v ≠ 0 ∧ (B * A).mulVec v = value • v := by
  have forward {S T : Type} [Fintype S] [Fintype T]
      (C : Matrix S T K) (D : Matrix T S K)
      (source : ∃ u : S → K, u ≠ 0 ∧ (C * D).mulVec u = value • u) :
      ∃ v : T → K, v ≠ 0 ∧ (D * C).mulVec v = value • v := by
    obtain ⟨u,live,eigen⟩ := source
    let e := rectangularProductEigenspacesEquiv C D value nonzero
    let left : eigenspace (Matrix.toLin' (C * D)) value :=
      ⟨u, mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact eigen)⟩
    let right := e left
    refine ⟨right.val, fun zero => ?_, ?_⟩
    · have dead : right = 0 := Subtype.ext zero
      have equal : e left = e 0 := dead.trans (map_zero e).symm
      exact live (congrArg Subtype.val (e.injective equal))
    · have read := mem_eigenspace_iff.mp right.property
      rwa [Matrix.toLin'_apply] at read
  exact ⟨forward A B, forward B A⟩

end SymPlGH.Core
