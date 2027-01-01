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
# The algebra of (C2) for the cable of the lift through the adjoined pairs (Section 15)

Lemma 15.17 (the embedding respects the passage of `X^c`), Section 15 (the
crossing is the restriction to the realisation of the passage through the physical word, and `F_R(X_)` is the
direct sum over the position pairs `c` of the transported `X^c`, each with its passage).

* `c2_cut_algebra`: a cable cut from a passage carried by the presentation, with the cut carried to the realized
  projection, satisfies (C2);
* `c2_sum_kron`: a sum beside a matrix;
* `c2_of_copies`: **(C2) for the sum of the copies over the merges from (C2) at every copy**, for the copy
  `(m_c ⊗ 1)ᴴ i` of the presentation;
* `c2_copy_of_tie`: **(C2) at a copy from the tie** of the lift with the presented word on the range of a projection,
  the passage of the regular frame carried by the presentation and the tie carried to the realized projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Codes.FrameChain

/-- A sum beside a matrix is the sum of the products. -/
theorem c2_sum_kron {ι A B C' D' : Type} [Fintype ι] (f : ι → Matrix A B ℂ) (M : Matrix C' D' ℂ) :
    (∑ c, f c) ⊗ₖ M = ∑ c, f c ⊗ₖ M := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **(C2) from its copies** (Section 15): for merges `m_c` with `∑ m_c m_cᴴ = 1`, the cable
`Old′ = ∑_c ((m_c ⊗ 1) ⊗ 1) Old_c (1 ⊗ (m_c ⊗ 1))ᴴ` satisfies (C2) for the presentation `i` when every copy `Old_c`
satisfies (C2) for the copy `i_c = (m_c ⊗ 1)ᴴ i` of the presentation. -/
theorem c2_of_copies {ι K Kc W K' Xc : Type} [Fintype ι] [Fintype K] [DecidableEq K] [Fintype Kc] [DecidableEq Kc]
    [Fintype W] [DecidableEq W] [Fintype K'] [DecidableEq K'] [Fintype Xc] [DecidableEq Xc]
    (m : ι → Matrix Kc K ℂ) (hsum : ∑ c, m c * (m c)ᴴ = 1)
    (Old : ι → Matrix ((K × W) × Xc) (Xc × (K × W)) ℂ) (i : Matrix (Kc × W) K' ℂ)
    (cx : Matrix (Xc × K') (K' × Xc) ℂ) (Eh : Matrix (K' × Xc) (K' × Xc) ℂ)
    (hc : ∀ c, Old c * ((1 : Matrix Xc Xc ℂ) ⊗ₖ ((m c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i)) =
      (((m c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh * cxᴴ) :
    (∑ c, ((m c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Old c *
        ((1 : Matrix Xc Xc ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix W W ℂ)))ᴴ) * ((1 : Matrix Xc Xc ℂ) ⊗ₖ i) =
      (i ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh * cxᴴ := by
  have hs : ∑ c, (m c ⊗ₖ (1 : Matrix W W ℂ)) * (m c ⊗ₖ (1 : Matrix W W ℂ))ᴴ = 1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    rw [← c2_sum_kron, hsum, Matrix.one_kronecker_one]
  have term : ∀ c, ((m c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Old c *
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix W W ℂ)))ᴴ * ((1 : Matrix Xc Xc ℂ) ⊗ₖ i) =
      (((m c ⊗ₖ (1 : Matrix W W ℂ)) * (m c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * i) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh * cxᴴ := by
    intro c
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc _ _ ((1 : Matrix Xc Xc ℂ) ⊗ₖ i),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hc c, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc (m c ⊗ₖ (1 : Matrix W W ℂ))]
  rw [Matrix.sum_mul]
  simp only [term]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← c2_sum_kron, ← Matrix.sum_mul, hs, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Codes.FrameChain
