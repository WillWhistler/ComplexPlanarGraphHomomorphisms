module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
# Merges with orthogonal isometric ranges multiply summandwise (Lemma 15.17)

See Lemma 15.17.

For two families of isometries `L c`, `R c` with orthogonal ranges (`(L c)ᴴ L c' = δ_(c c')`), the merged sum of a
product of summands is the product of the merged sums:

* `merge_mul_of_orth`: `L c ⬝ A_c = (Σ_c' L c' A_c' (L c')ᴴ) ⬝ L c`;
* `sum_merge_conj_mul`: **`Σ_c L c (A_c X_c B_c) (R c)ᴴ = (Σ L A Lᴴ)(Σ L X Rᴴ)(Σ R B Rᴴ)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix

variable {ι R R0 S S0 : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype R0] [Fintype S] [Fintype S0]
  [DecidableEq R0] [DecidableEq S0]

/-- A merge followed by a summand is the merged sum followed by the merge. -/
theorem merge_mul_of_orth (L : ι → Matrix R R0 ℂ)
    (hL : ∀ c c', (L c)ᴴ * L c' = if c = c' then 1 else 0) (A : ι → Matrix R0 R0 ℂ) (c : ι) :
    L c * A c = (∑ c', L c' * A c' * (L c')ᴴ) * L c := by
  rw [Matrix.sum_mul, Finset.sum_eq_single c]
  · rw [Matrix.mul_assoc, hL, ite_eq_left_of_eq_true _ _ (eq_true rfl), Matrix.mul_one]
  · intro c' _ hc'
    rw [Matrix.mul_assoc, hL, ite_eq_right_of_eq_false _ _ (eq_false hc'), Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **Merges with orthogonal isometric ranges multiply summandwise**:
`Σ_c L c (A_c X_c B_c) (R c)ᴴ = (Σ L A Lᴴ)(Σ L X Rᴴ)(Σ R B Rᴴ)`. -/
theorem sum_merge_conj_mul (L : ι → Matrix R R0 ℂ) (Rm : ι → Matrix S S0 ℂ)
    (hL : ∀ c c', (L c)ᴴ * L c' = if c = c' then 1 else 0)
    (hR : ∀ c c', (Rm c)ᴴ * Rm c' = if c = c' then 1 else 0)
    (A : ι → Matrix R0 R0 ℂ) (X : ι → Matrix R0 S0 ℂ) (B : ι → Matrix S0 S0 ℂ) :
    ∑ c, L c * (A c * X c * B c) * (Rm c)ᴴ =
      (∑ c, L c * A c * (L c)ᴴ) * (∑ c, L c * X c * (Rm c)ᴴ) * (∑ c, Rm c * B c * (Rm c)ᴴ) := by
  have hB : ∀ c, B c * (Rm c)ᴴ = (Rm c)ᴴ * (∑ c', Rm c' * B c' * (Rm c')ᴴ) := by
    intro c
    have h := merge_mul_of_orth (fun c => Rm c) hR (fun c => (B c)ᴴ) c
    have h2 := congrArg conjTranspose h
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sum] at h2
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [Matrix.mul_assoc]
  have rhs : (∑ c, L c * A c * (L c)ᴴ) * (∑ c, L c * X c * (Rm c)ᴴ) * (∑ c, Rm c * B c * (Rm c)ᴴ) =
      ∑ c, (∑ c', L c' * A c' * (L c')ᴴ) * (L c * X c * (Rm c)ᴴ) * (∑ c', Rm c' * B c' * (Rm c')ᴴ) := by
    rw [Matrix.mul_sum Finset.univ (fun c => L c * X c * (Rm c)ᴴ) (∑ c, L c * A c * (L c)ᴴ), Matrix.sum_mul]
  rw [rhs]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : L c * (A c * X c * B c) * (Rm c)ᴴ = (L c * A c) * X c * (B c * (Rm c)ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [h1, merge_mul_of_orth L hL A c, hB c]
  simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd
