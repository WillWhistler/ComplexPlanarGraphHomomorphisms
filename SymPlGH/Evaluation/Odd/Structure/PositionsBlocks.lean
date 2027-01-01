module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Block lemmas of the two charts

Lemma 15.16 (ranks and the two charts; descent: the equivalence permutes the blocks preserving their sizes).

* `sum_ge_sq_of_sum_inv` and `eq_of_sum_eq_sq`: in a block with positive density
  eigenvalues `d_i` and `∑ d_i⁻¹ = 1` (specialness), `∑ d_i ≥ n²`, with equality only if
  every `d_i = n`. The proof is `∑ d_i - n² = ∑ (d_i - n)² / d_i`.
* `sum_single_mul_single`: `∑_{i,j} E_{ij} z E_{ji} = (tr z) 1`, so the contraction
  `n⁻¹ ∑ E_{ij} z E_{ji}` of Lemma 15.16 is `(rank z / n) 1` for a projection `z`.
* `comp_eq_of_sum_mul_eq`: if a permutation `π` of the blocks satisfies
  `∑ n_β n_{πβ} = ∑ n_β²`, it preserves the block sizes (Lemma 15.16: `∑ (n_β - n_{πβ})² = 0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix
open scoped BigOperators

/-- **For Lemma 15.16.** `∑_{i,j} E_{ij} z E_{ji} = (tr z) • 1`. -/
theorem sum_single_mul_single {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (z : Matrix n n R) :
    ∑ i, ∑ j, single i j (1 : R) * z * single j i 1 = trace z • (1 : Matrix n n R) := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,single_apply,Matrix.smul_apply,Matrix.one_apply,trace,diag_apply,
    smul_eq_mul]
  by_cases h : a = b
  · subst h
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq',ite_and]
  · simp [h,Ne.symm h,Finset.sum_ite_eq,Finset.sum_ite_eq',ite_and]

/-! ## The neutral block at a last colour (Lemma 15.16) -/

end SymPlGH.Evaluation.Odd.Structure
