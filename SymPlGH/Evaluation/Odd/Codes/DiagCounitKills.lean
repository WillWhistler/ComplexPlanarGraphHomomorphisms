module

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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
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
# The trace of the left leg kills the atoms off the vacuum (Lemma 15.17)

Lemma 15.17 (the trace of the left leg is the counit of `W Wᵛ` read through the chart),
Lemma 15.17.

The trace of the left leg at a coordinate `b` of the host is `ε₂(b) = Σ_x X((x, x), b)`, the diagonal sum of the block
`X` of the reading of the chart at the copied point pair (`trace_cellMidL_legL`). With the unit of `W Wᵛ` read as the
diagonal vector `δ = Σ_x e_(x,x)` (`pairDiagVec`):

* `diag_sum_eq_vecMul`: `ε₂ = δᴴ X`;
* `diag_sum_kills`: **`Σ_v A_(v k) ε₂(v) = 0`** for an atom `A` off the vacuum, when the block is unital
  (`X η_H = δ`) with Gram `σ P`, `P η_H = η_H` (the chart laws read at the copied point pair): the premise `hf` of
  `pinGrade_emb_kills` with `f = ε₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

/-- **The diagonal vector** `Σ_x e_(x,x)`, the unit of `W Wᵛ` in coordinates. -/
def pairDiagVec (I : Type) [DecidableEq I] : I × I → ℂ := fun p => if p.1 = p.2 then 1 else 0

end SymPlGH.Evaluation.Odd.Codes
