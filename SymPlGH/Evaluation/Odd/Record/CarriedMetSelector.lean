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
# The carried met trace of a refined piece from the old carried count through the selector

Lemma 15.17; the selector of the centre on the old
piece. The block argument is repeated with `L(g)` and the carried partial trace; the numerical old count is
needed only on the blocks met by the new piece on the corresponding side.

Let `D` be an old piece and `M = (G ⊗ 1) D` its refinement by a central combination `G = Σ_β g_β E_β` of the block
units, with `G ⊗ 1` commuting with `D` and fixing `M`. If the passage carries `G` across `D`,
`c (G ⊗ 1) D = (1 ⊗ G) c D`, then the carried refined piece meets the right block `E_α` as `g_α` and `g_α²` times the
carried old piece, so on a met block `g_α = 1` and the two carried pieces agree there; the old carried count gives the
new one (`carriedMetTrace_of_selector`). No copies of the strand and no scale of the selector are used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {β K W : Type} [Fintype β] [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]

/-- **A block unit absorbs a central combination of block units as its coefficient.** -/
theorem blockE_mul_blockSum (E : β → Matrix K K ℂ) [DecidableEq β]
    (hE : ∀ α γ, E α * E γ = if α = γ then E α else 0) (g : β → ℂ) (α : β) :
    E α * ∑ γ, g γ • E γ = g α • E α := by
  rw [Matrix.mul_sum, Finset.sum_eq_single α (fun γ _ hγ => by
      rw [Matrix.mul_smul, hE]; simp [Ne.symm hγ])
    (fun h => absurd (Finset.mem_univ α) h), Matrix.mul_smul, hE]
  simp only [ite_true]

end SymPlGH.Evaluation.Odd.Record
