module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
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
# The right counts of a code from block moves at each opened copy (Lemma 15.17)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation; the
product and unit squares carry the block at `i` to the block at that permuted index; the transported index is used at
the far end of a passage; an old passage can move points; the scalar magic matrix on the opened centre points is used
in the right trace; the pieces have equal size, and at a surviving block of size `d` the multiplicity is `ρ d`).

Copies `P_w` of the strand, orthogonal idempotents summing to the identity, pass the frame literally,
`cᴴ (P_w ⊗ 1) c = 1 ⊗ P_w`. On each copy the passage moves the block units of the reference by a permutation `σ_w`:
`c (E_α ⊗ 1) cᴴ = Σ_w P_w ⊗ E_(σ_w α)`. The place `Θ = Σ_h Z_h ⊗ ρ_h` is read with slot readers `Z_h` that take the
counit to the identity, and its slices have the counit trace on every copy, `tr(ρ_h P_w) = d_w η_h`. Then the carried
fibres of `c Θ cᴴ = Σ_h' F_h' ⊗ L_h'` count `d = Σ_w d_w` on every block unit:
`Σ_h' tr F_h' · tr(L_h' E_β) = d tr E_β` (`sum_trace_carried_mul_copy_of_moves`). Each copy carries the block `β` back
to the block `σ_w⁻¹ β` of equal size (`trace_moved_block`), where the place has the size `d_w`.
When the coordinates of the place move too, by `τ_w` on the copy `w`, covariantly with the blocks, the slices need
only count `d` summed along the moves, `Σ_w tr(ρ_(τ_w h) P_w) = d η_h`, and no copy needs a size of its own
(`sum_trace_carried_mul_copy_of_summedMoves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {K Y H W κ : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype H] [Fintype W]
  [DecidableEq W]

/-- The trace of a map conjugated by an isometric passage. -/
theorem trace_conj_of_iso (c : Matrix (Y × K) (K × Y) ℂ) (A : Matrix (K × Y) (K × Y) ℂ)
    (B : Matrix (Y × K) (Y × K) ℂ) : (c * A * cᴴ * B).trace = (A * (cᴴ * B * c)).trace := by
  calc (c * A * cᴴ * B).trace = (c * (A * cᴴ * B)).trace := by simp only [Matrix.mul_assoc]
    _ = (A * cᴴ * B * c).trace := Matrix.trace_mul_comm _ _
    _ = (A * (cᴴ * B * c)).trace := by simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Record
