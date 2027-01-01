module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic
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
# (Lemma 27.14): from scalars to tensors

Lemma 27.14, in coordinates. Let `A, P` be functions on a
finite set. If `Σ |A|² = Σ |P|²` and `Σ A d = Σ P d` for every `d` of a
set `D` whose closure contains `conj ∘ P`, then `A = P`
(`eq_of_norm_eq_of_pairing`): the mixed term passes to the limit, so
`⟨A, P⟩ = ‖P‖²` and `‖A - P‖² = 0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open scoped ComplexConjugate

variable {X : Type} [Fintype X]

/-- **(Lemma 27.14).** -/
theorem eq_of_norm_eq_of_pairing {A P : X → ℂ} {D : Set (X → ℂ)}
    (hnorm : ∑ x, A x * conj (A x) = ∑ x, P x * conj (P x))
    (hpair : ∀ d ∈ D, ∑ x, A x * d x = ∑ x, P x * d x)
    (hcl : (fun x => conj (P x)) ∈ closure D) : A = P := by
  -- the mixed term
  have hcont : Continuous fun d : X → ℂ => ∑ x, (A x - P x) * d x := by
    fun_prop
  have hzero : ∀ d ∈ closure D, ∑ x, (A x - P x) * d x = 0 := by
    intro d hd
    have hsub : D ⊆ {d | ∑ x, (A x - P x) * d x = 0} := fun d hd' => by
      simp only [Set.mem_ofPred_eq, sub_mul, Finset.sum_sub_distrib, hpair d hd', sub_self]
    have hclosed : IsClosed {d : X → ℂ | ∑ x, (A x - P x) * d x = 0} :=
      isClosed_eq hcont continuous_const
    exact closure_minimal hsub hclosed hd
  have hmix := hzero _ hcl
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hmix
  -- the norm of the difference
  have hn : ∑ x, (A x - P x) * conj (A x - P x) = 0 := by
    have hmix' : ∑ x, P x * conj (A x) = ∑ x, P x * conj (P x) := by
      have := congrArg conj hmix
      simp only [map_sum, map_mul, Complex.conj_conj] at this
      calc ∑ x, P x * conj (A x) = ∑ x, conj (A x) * P x :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = ∑ x, conj (P x) * P x := this
        _ = ∑ x, P x * conj (P x) := Finset.sum_congr rfl fun x _ => mul_comm _ _
    have : ∑ x, (A x - P x) * conj (A x - P x) =
        (∑ x, A x * conj (A x)) - ∑ x, A x * conj (P x) - ∑ x, P x * conj (A x) +
          ∑ x, P x * conj (P x) := by
      simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [this, hnorm, hmix, hmix']
    ring
  funext x
  have hterm : ∀ y, (A y - P y) * conj (A y - P y) = ((Complex.normSq (A y - P y) : ℝ) : ℂ) :=
    fun y => Complex.mul_conj _
  simp only [hterm] at hn
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hn
  have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg _).mp hn x
    (Finset.mem_univ x)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)

end SymPlGH.Hardness.Sorted.Cycles
