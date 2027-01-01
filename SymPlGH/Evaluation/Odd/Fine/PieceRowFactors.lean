module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# Factors combined along the row coefficients of a comparison code (Lemma 15.17)

Lemma 15.17.

When the head cut of the passed slices is read through the row form, `F_t ρ_h = Σ_ℓ T_t(ℓ, h) F_t Q_ℓ`, the factors of a
piece are combined along the row coefficients, `A'_(t, ℓ) = Σ_h T_t(ℓ, h) A_(t, h)`. Pins selecting the factors at
their pin select the combined factors at the same pin (`pins_select_rowComb`, `rowComb_mul_pins_select`). Factors of
the passage scalar on the word of the slices commute with any pinned block (`mul_kron_one_smul_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {ι T L H : Type} [Fintype ι] [DecidableEq ι] [DecidableEq T] [Fintype H]

/-- **Pins select the factors combined along the row coefficients, from the left** (Lemma 15.17). -/
theorem pins_select_rowComb (F : T → Matrix ι ι ℂ) (A : T × H → Matrix ι ι ℂ)
    (hA : ∀ s q, F s * A q = if s = q.1 then A q else 0) (c : T → L → H → ℂ) (s : T) (x : T × L) :
    F s * ∑ h, c x.1 x.2 h • A (x.1, h) = if s = x.1 then ∑ h, c x.1 x.2 h • A (x.1, h) else 0 := by
  rw [Finset.mul_sum]
  by_cases hs : s = x.1
  · simp only [Matrix.mul_smul, hA, hs, ↓reduceIte]
  · simp only [Matrix.mul_smul, hA, hs, ↓reduceIte, smul_zero, Finset.sum_const_zero]

/-- **Pins select the factors combined along the row coefficients, from the right** (Lemma 15.17). -/
theorem rowComb_mul_pins_select (F : T → Matrix ι ι ℂ) (A : T × H → Matrix ι ι ℂ)
    (hA : ∀ s q, A q * F s = if s = q.1 then A q else 0) (c : T → L → H → ℂ) (s : T) (x : T × L) :
    (∑ h, c x.1 x.2 h • A (x.1, h)) * F s = if s = x.1 then ∑ h, c x.1 x.2 h • A (x.1, h) else 0 := by
  rw [Finset.sum_mul]
  by_cases hs : s = x.1
  · simp only [Matrix.smul_mul, hA, hs, ↓reduceIte]
  · simp only [Matrix.smul_mul, hA, hs, ↓reduceIte, smul_zero, Finset.sum_const_zero]

/-- **A factor scalar on the word of the slices commutes with a pinned block**:
`P (1 ⊗ c 1)_ae = (c 1) P`. -/
theorem mul_kron_one_smul_one {Hw V HV : Type} [Fintype Hw] [DecidableEq Hw] [Fintype V] [DecidableEq V]
    [Fintype HV] [DecidableEq HV] (P : Matrix V HV ℂ) (ae : HV ≃ Hw × V) (c : ℂ) :
    P * ((1 : Matrix Hw Hw ℂ) ⊗ₖ (c • (1 : Matrix V V ℂ))).submatrix ae ae = (c • (1 : Matrix V V ℂ)) * P := by
  have e : ((1 : Matrix Hw Hw ℂ) ⊗ₖ (c • (1 : Matrix V V ℂ))).submatrix ae ae = c • (1 : Matrix HV HV ℂ) := by
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Fine
