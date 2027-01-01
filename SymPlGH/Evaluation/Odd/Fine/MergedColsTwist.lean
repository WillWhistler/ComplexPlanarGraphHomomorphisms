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
# Merged columns moved by a unitary conjugation of the merge (Lemmas 13.27 and 15.17)

Lemma 13.27, Lemma 15.17 (the merges are made one pair at a time).

For a matrix `X = (1_T ⊗ B)` read on rows `(T × P) × Y` through a map keeping the old index, and a merge `st`:

* `Fine.besideOld_comm`: a matrix on the old index alone passes through `X`;
* `Fine.mergedCols_of_conj`: **if `st = (α ⊗ 1) st' αᴴ`, then `(stᴴ ⊗ 1) X = (α ⊗ 1) (st'ᴴ ⊗ 1) X (αᴴ ⊗ 1)`**;
* `Fine.mergedFactor_of_conj`: **a factorization `(st'ᴴ ⊗ 1) X = G (st'ᴴ ⊗ 1) X'` gives
  `(stᴴ ⊗ 1) X = ((α ⊗ 1) G (αᴴ ⊗ 1)) (stᴴ ⊗ 1) X'`**;
* `Fine.mergedFix_of_conj`: **a fixed vector `A (st'ᴴ ⊗ 1) X = (st'ᴴ ⊗ 1) X` gives
  `((α ⊗ 1) A (αᴴ ⊗ 1)) (stᴴ ⊗ 1) X = (stᴴ ⊗ 1) X`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {T P Yo Z C : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype Yo] [DecidableEq Yo]
  [Fintype Z] [DecidableEq Z] [Fintype C] [DecidableEq C]

/-- **A matrix on the old index passes through a matrix beside the old index** read through a map keeping it. -/
theorem besideOld_comm (A : Matrix T T ℂ) (B : Matrix Z C ℂ) (ψ : P × Yo → Z) :
    ((A ⊗ₖ (1 : Matrix P P ℂ)) ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id =
      ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id *
        (A ⊗ₖ (1 : Matrix C C ℂ)) := by
  ext ⟨⟨t, p⟩, y⟩ ⟨a, c⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.one_apply,
    id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  ring

variable {C' Z' Yo' : Type} [Fintype C'] [DecidableEq C'] [Fintype Z'] [DecidableEq Z'] [Fintype Yo']
  [DecidableEq Yo']

/-- **Merged columns at a conjugated merge** (Lemma 13.27): if `st = (α ⊗ 1) st' αᴴ` then
`(stᴴ ⊗ 1) X = (α ⊗ 1) (st'ᴴ ⊗ 1) X (αᴴ ⊗ 1)` for `X` beside the old index. -/
theorem mergedCols_of_conj (α : Matrix T T ℂ) (st st' : Matrix (T × P) T ℂ)
    (hst : st = (α ⊗ₖ (1 : Matrix P P ℂ)) * st' * αᴴ) (B : Matrix Z C ℂ) (ψ : P × Yo → Z) :
    (stᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id =
      (α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * (st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id *
          (αᴴ ⊗ₖ (1 : Matrix C C ℂ)) := by
  have hsth : stᴴ = α * st'ᴴ * (αᴴ ⊗ₖ (1 : Matrix P P ℂ)) := by
    rw [hst, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, Matrix.mul_assoc]
  have hsplit : stᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ) =
      (α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * (st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((αᴴ ⊗ₖ (1 : Matrix P P ℂ)) ⊗ₖ (1 : Matrix Yo Yo ℂ)) := by
    rw [hsth, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hsplit, Matrix.mul_assoc, besideOld_comm]
  simp only [Matrix.mul_assoc]

/-- **A merged factorization at a conjugated merge** (Lemma 13.27): `(st'ᴴ ⊗ 1) X = G (st'ᴴ ⊗ 1) X'` gives
`(stᴴ ⊗ 1) X = ((α ⊗ 1) G (αᴴ ⊗ 1)) (stᴴ ⊗ 1) X'` when `st = (α ⊗ 1) st' αᴴ`, `αᴴ α = 1`. -/
theorem mergedFactor_of_conj (α : Matrix T T ℂ) (hα : αᴴ * α = 1) (st st' : Matrix (T × P) T ℂ)
    (hst : st = (α ⊗ₖ (1 : Matrix P P ℂ)) * st' * αᴴ) (B : Matrix Z C ℂ) (ψ : P × Yo → Z)
    (B' : Matrix Z' C ℂ) (ψ' : P × Yo' → Z') (G : Matrix (T × Yo) (T × Yo') ℂ)
    (h : (st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id =
      G * (st'ᴴ ⊗ₖ (1 : Matrix Yo' Yo' ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B').submatrix (fun r : (T × P) × Yo' => (r.1.1, ψ' (r.1.2, r.2))) id) :
    (stᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id =
      ((α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * G * (αᴴ ⊗ₖ (1 : Matrix Yo' Yo' ℂ))) * (stᴴ ⊗ₖ (1 : Matrix Yo' Yo' ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B').submatrix (fun r : (T × P) × Yo' => (r.1.1, ψ' (r.1.2, r.2))) id := by
  have hαα : (αᴴ ⊗ₖ (1 : Matrix Yo' Yo' ℂ)) * (α ⊗ₖ (1 : Matrix Yo' Yo' ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hα, Matrix.mul_one, Matrix.one_kronecker_one]
  simp only [Matrix.mul_assoc]
  rw [mergedCols_of_conj α st st' hst B ψ]
  simp only [Matrix.mul_assoc]
  rw [mergedCols_of_conj α st st' hst B' ψ']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) _ (αᴴ ⊗ₖ (1 : Matrix C C ℂ)), h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (αᴴ ⊗ₖ (1 : Matrix Yo' Yo' ℂ)) (α ⊗ₖ (1 : Matrix Yo' Yo' ℂ)), hαα, Matrix.one_mul]

/-- **A fixed merged vector at a conjugated merge** (Lemma 13.27): `A (st'ᴴ ⊗ 1) X = (st'ᴴ ⊗ 1) X` gives
`((α ⊗ 1) A (αᴴ ⊗ 1)) (stᴴ ⊗ 1) X = (stᴴ ⊗ 1) X` when `st = (α ⊗ 1) st' αᴴ`, `αᴴ α = 1`. -/
theorem mergedFix_of_conj (α : Matrix T T ℂ) (hα : αᴴ * α = 1) (st st' : Matrix (T × P) T ℂ)
    (hst : st = (α ⊗ₖ (1 : Matrix P P ℂ)) * st' * αᴴ) (B : Matrix Z C ℂ) (ψ : P × Yo → Z)
    (A : Matrix (T × Yo) (T × Yo) ℂ)
    (h : A * ((st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id) =
      (st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id) :
    ((α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ))) * ((stᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id) =
      (stᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id := by
  have hαα : (αᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) * (α ⊗ₖ (1 : Matrix Yo Yo ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hα, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [mergedCols_of_conj α st st' hst B ψ]
  calc (α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
        ((α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * (st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
          ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id *
          (αᴴ ⊗ₖ (1 : Matrix C C ℂ)))
      = (α ⊗ₖ (1 : Matrix Yo Yo ℂ)) * (A * ((αᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) * (α ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
          ((st'ᴴ ⊗ₖ (1 : Matrix Yo Yo ℂ)) *
          ((1 : Matrix T T ℂ) ⊗ₖ B).submatrix (fun r : (T × P) × Yo => (r.1.1, ψ (r.1.2, r.2))) id))) *
          (αᴴ ⊗ₖ (1 : Matrix C C ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hαα, Matrix.one_mul, h]; simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
