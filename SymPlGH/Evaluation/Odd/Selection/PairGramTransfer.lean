module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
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
# The Gram of a product read through an isometric multiplicative reading (Lemma 15.17)

See Lemma 15.17.

Let a product of vectors be given by a matrix `prod : Matrix V (V × V) ℂ`, `(u, v) ↦ prod (u ⊗ v)`, and let `Φ` read
vectors as matrices isometrically for the trace form and multiplicatively, `Φ (prod (u ⊗ v)) = Φ u Φ v` (the reading
of the pair of host letters in the comparison model). For a family `f_k` of vectors and the sum
`E = Σ_k f_k f_k^*` of its rank-one maps:

* `kron_rankOne`: `(a a^*) ⊗ (b b^*) = (a ⊗ b)(a ⊗ b)^*`;
* `read_gram_sum`: **the reading of `prod (E ⊗ E) prod^* w` is `Σ_{k,l} ⟨Φ f_k Φ f_l, Φ w⟩ Φ f_k Φ f_l`**. With `E` the
  range of the code (an orthonormal family) this is the reading of the Gram `v v^*` of its product, and with `E` the
  centre of the code it is the reading of the diagram of F5 2; both become sums over the loop basis
  (`LoopSystem.pairUnitL_gram`, `LoopSystem.pairUnitL_gram_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker

section Transfer

variable {V N κ : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] [Fintype κ]

/-- The vector of a pair of vectors. -/
def pairFun (a b : V → ℂ) : V × V → ℂ := fun p => a p.1 * b p.2

theorem kron_rankOne (a b : V → ℂ) :
    vecMulVec a (star a) ⊗ₖ vecMulVec b (star b) = vecMulVec (pairFun a b) (star (pairFun a b)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kroneckerMap_apply, vecMulVec_apply, pairFun, Pi.star_apply, star_mul']
  ring

theorem rankOne_mulVec (a w : V → ℂ) : vecMulVec a (star a) *ᵥ w = (star a ⬝ᵥ w) • a := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- **The reading of `prod (E ⊗ E) prod^* w`** for `E = Σ_k f_k f_k^*`: the sum over pairs of the family of the trace
form of the read product with the read vector, times the read product. -/
theorem read_gram_sum (prod : Matrix V (V × V) ℂ) (Φ : (V → ℂ) →ₗ[ℂ] Matrix N N ℂ)
    (hinner : ∀ u v : V → ℂ, ((Φ u)ᴴ * Φ v).trace = star u ⬝ᵥ v)
    (hmul : ∀ u v : V → ℂ, Φ (prod *ᵥ pairFun u v) = Φ u * Φ v) (f : κ → (V → ℂ)) (w : V → ℂ) :
    Φ (prod *ᵥ ((∑ k, vecMulVec (f k) (star (f k))) ⊗ₖ (∑ k, vecMulVec (f k) (star (f k))) *ᵥ (prodᴴ *ᵥ w))) =
      ∑ k, ∑ l, ((Φ (f k) * Φ (f l))ᴴ * Φ w).trace • (Φ (f k) * Φ (f l)) := by
  have hE : (∑ k, vecMulVec (f k) (star (f k))) ⊗ₖ (∑ k, vecMulVec (f k) (star (f k))) =
      ∑ k, ∑ l, vecMulVec (pairFun (f k) (f l)) (star (pairFun (f k) (f l))) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, vecMulVec_apply, pairFun, Pi.star_apply, star_mul',
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hcoef : ∀ k l, star (pairFun (f k) (f l)) ⬝ᵥ (prodᴴ *ᵥ w) =
      ((Φ (f k) * Φ (f l))ᴴ * Φ w).trace := by
    intro k l
    rw [dotProduct_mulVec, ← hmul, hinner, star_mulVec]
  rw [hE, sum_mulVec]
  simp only [sum_mulVec, rankOne_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, hmul, hcoef]

end Transfer

end SymPlGH.Evaluation.Odd.Selection
