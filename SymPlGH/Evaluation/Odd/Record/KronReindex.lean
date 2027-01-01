module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
# Kronecker products against a matrix reindexed in its second factor

A product `(A ⊗ B) M'` with `M' = M` reindexed by `1 × g` is the reindexing of `(A ⊗ B') M` with `B'` the matrix `B`
read back along `g` (`kron_mul_submatrix_prodCongr`). So a statement `(A ⊗ B) M' = (A ⊗ 1) M'` on the reindexed
coordinates is the same statement on the original ones (`kron_fix_submatrix_prodCongr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y Z : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A Kronecker product against a matrix reindexed by a matching keeping the first coordinate** is the reindexing of
the product with the second factor read back. -/
theorem kron_mul_submatrix_of_fst (f : r × Y ≃ r × Z) (g : Y ≃ Z) (hf : ∀ p, f p = (p.1, g p.2))
    (A : Matrix r r ℂ) (B : Matrix Y Y ℂ) (M : Matrix (r × Z) (r × Z) ℂ) :
    (A ⊗ₖ B) * M.submatrix f f = ((A ⊗ₖ B.submatrix g.symm g.symm) * M).submatrix f f := by
  have e : A ⊗ₖ B = (A ⊗ₖ B.submatrix g.symm g.symm).submatrix f f := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp [hf, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
  rw [e, Matrix.submatrix_mul_equiv]

/-- **A fixed-point statement on coordinates reindexed by a matching keeping the first coordinate** is the statement
on the original ones. -/
theorem kron_fix_submatrix_of_fst (f : r × Y ≃ r × Z) (g : Y ≃ Z) (hf : ∀ p, f p = (p.1, g p.2))
    (A : Matrix r r ℂ) (B : Matrix Y Y ℂ) (M : Matrix (r × Z) (r × Z) ℂ)
    (h : (A ⊗ₖ B.submatrix g.symm g.symm) * M = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * M) :
    (A ⊗ₖ B) * M.submatrix f f = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * M.submatrix f f := by
  rw [kron_mul_submatrix_of_fst f g hf, kron_mul_submatrix_of_fst f g hf, h, Matrix.submatrix_one_equiv]

end SymPlGH.Evaluation.Odd.Record
