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
# A sum of Kronecker products acting on a part through eigenvalues (Lemma 15.17)

Lemma 15.17 (on the diagonal at the common reference, `κ(j_i ⊗ x) = x p_i`).

A matrix `∑_w B_w ⊗ P_w` acts on a part `Bb ⊗ M` whose second factor is a common eigenvector of the `P_w`
(`P_w M = λ_w M`) as `(∑_w λ_w B_w) ⊗ 1` (`sum_kron_mul_kron_eigen`). A Kronecker product beside an identity
and reindexed by the splitting of the coordinates of the second factor is again a Kronecker product
(`kron_kron_one_submatrix_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {G Y ι : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype ι]

/-- A sum of matrices beside a fixed matrix in a Kronecker product. -/
theorem sum_kron_left_eq (f : ι → Matrix G G ℂ) (M : Matrix Y Y ℂ) :
    (∑ w, f w) ⊗ₖ M = ∑ w, f w ⊗ₖ M := by
  ext p q
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- The splitting of the coordinates `G × Y` along `τ : Y ≃ Y₁ × Y₂`. -/
def kronSplitIdx (τ : Y ≃ Y₁ × Y₂) : G × Y → (G × Y₁) × Y₂ :=
  fun p => ((p.1, (τ p.2).1), (τ p.2).2)

/-- **A Kronecker product beside an identity, split**: `((B ⊗ P) ⊗ 1)` reindexed by the splitting of the second
coordinates is `B ⊗ (P ⊗ 1)` with `P ⊗ 1` reindexed. -/
theorem kron_kron_one_submatrix_split (τ : Y ≃ Y₁ × Y₂) (B : Matrix G G ℂ) (P : Matrix Y₁ Y₁ ℂ) :
    ((B ⊗ₖ P) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (kronSplitIdx τ) (kronSplitIdx τ) =
      B ⊗ₖ ((P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix τ τ) := by
  ext p q
  simp only [submatrix_apply, kroneckerMap_apply, kronSplitIdx, mul_assoc]

/-- **A sum of Kronecker products beside an identity, split.** -/
theorem sum_kron_kron_one_submatrix_split (τ : Y ≃ Y₁ × Y₂) (B : ι → Matrix G G ℂ) (P : ι → Matrix Y₁ Y₁ ℂ) :
    ((∑ w, B w ⊗ₖ P w) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (kronSplitIdx τ) (kronSplitIdx τ) =
      ∑ w, B w ⊗ₖ ((P w ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix τ τ) := by
  rw [sum_kron_left_eq]
  ext p q
  simp only [submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrFun (congrFun (kron_kron_one_submatrix_split τ (B w) (P w)) p) q

end SymPlGH.Evaluation.Odd.Record
