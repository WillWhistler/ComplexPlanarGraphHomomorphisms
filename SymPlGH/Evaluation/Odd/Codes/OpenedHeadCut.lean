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
# The head cut commutes with the opened passage of the comparison code (Section 15)

See Section 15.

Let `Z_J x`, `Z_s p` be the frame factors of the comparison code and of an old sort at fixed places, `S x` the blocks
of the passage of the comparison code through the head letter at a fixed output, `B p` the reference row of the old
passage through it, and `C` the mixed crossing, unitary (`C Cᴴ = 1`). The reader crossing law
`Z_J x Z_s p = Σ_(u, r) C_((u, r), (p, x)) Z_s r Z_J u` and the half-braid at the reference row
`B p S x = Σ_(u, r) C_((u, r), (p, x)) S u B r` give, for `K = Σ_x Z_J x ⊗ (S x)ᴴ` and the head cut
`D = Σ_p Z_s p ⊗ (B p)ᴴ`, the commutation `K D = D K` (`openedPass_comm_headCut`): the crossings cancel by
`C Cᴴ = 1`, although `B p` and `S x` need not commute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {G Y P Q : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype P] [DecidableEq P]
  [Fintype Q] [DecidableEq Q]

/-- The Kronecker product of two linear combinations expands bilinearly. -/
theorem kronecker_sum_smul_sum_smul {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → ℂ) (M : ι → Matrix G G ℂ)
    (d : κ → ℂ) (N : κ → Matrix Y Y ℂ) :
    (∑ i, c i • M i) ⊗ₖ (∑ k, d k • N k) = ∑ i, ∑ k, (c i * d k) • (M i ⊗ₖ N k) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kronecker_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The opened passage of the comparison code commutes with the head cut.** -/
theorem openedPass_comm_headCut (Zj : Q → Matrix G G ℂ) (Zs : P → Matrix G G ℂ) (Sx : Q → Matrix Y Y ℂ)
    (Bp : P → Matrix Y Y ℂ) (C : Matrix (Q × P) (P × Q) ℂ) (hC : C * Cᴴ = 1)
    (hZ : ∀ x p, Zj x * Zs p = ∑ ur : Q × P, C ur (p, x) • (Zs ur.2 * Zj ur.1))
    (hB : ∀ p x, Bp p * Sx x = ∑ ur : Q × P, C ur (p, x) • (Sx ur.1 * Bp ur.2)) :
    (∑ x, Zj x ⊗ₖ (Sx x)ᴴ) * (∑ p, Zs p ⊗ₖ (Bp p)ᴴ) = (∑ p, Zs p ⊗ₖ (Bp p)ᴴ) * (∑ x, Zj x ⊗ₖ (Sx x)ᴴ) := by
  have hU : ∀ ur ur' : Q × P, ∑ px : P × Q, C ur px * star (C ur' px) = if ur = ur' then 1 else 0 := by
    intro ur ur'
    have e := congrFun (congrFun hC ur) ur'
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at e
    exact e
  have hB' : ∀ p x, (Sx x)ᴴ * (Bp p)ᴴ = ∑ ur : Q × P, star (C ur (p, x)) • ((Bp ur.2)ᴴ * (Sx ur.1)ᴴ) := by
    intro p x
    rw [← conjTranspose_mul, hB p x, conjTranspose_sum]
    simp only [conjTranspose_smul, conjTranspose_mul]
  set T : Q × P → Q × P → Matrix (G × Y) (G × Y) ℂ :=
    fun ur ur' => (Zs ur.2 * Zj ur.1) ⊗ₖ ((Bp ur'.2)ᴴ * (Sx ur'.1)ᴴ) with hT
  have hL : (∑ x, Zj x ⊗ₖ (Sx x)ᴴ) * (∑ p, Zs p ⊗ₖ (Bp p)ᴴ) =
      ∑ x, ∑ p, ∑ ur : Q × P, ∑ ur' : Q × P, (C ur (p, x) * star (C ur' (p, x))) • T ur ur' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_kronecker_mul, hZ x p, hB' p x, kronecker_sum_smul_sum_smul]
  have hswap : ∀ x, ∑ p, ∑ ur : Q × P, ∑ ur' : Q × P, (C ur (p, x) * star (C ur' (p, x))) • T ur ur' =
      ∑ ur : Q × P, ∑ ur' : Q × P, ∑ p, (C ur (p, x) * star (C ur' (p, x))) • T ur ur' := fun x => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ur _ => Finset.sum_comm
  have hL2 : (∑ x, Zj x ⊗ₖ (Sx x)ᴴ) * (∑ p, Zs p ⊗ₖ (Bp p)ᴴ) = ∑ ur : Q × P, T ur ur := by
    rw [hL, Finset.sum_congr rfl fun x _ => hswap x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ur _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ ur' : Q × P, ∑ x, ∑ p, (C ur (p, x) * star (C ur' (p, x))) • T ur ur' =
        (if ur = ur' then (1 : ℂ) else 0) • T ur ur' := fun ur' => by
      have hu := hU ur ur'
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hu
      rw [← hu, Finset.sum_smul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_smul.symm
    simp only [e, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq Finset.univ ur]
    simp
  rw [hL2, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ =>
    (show (Zs p * Zj x) ⊗ₖ ((Bp p)ᴴ * (Sx x)ᴴ) = _ from (mul_kronecker_mul _ _ _ _))

end SymPlGH.Evaluation.Odd.Codes
