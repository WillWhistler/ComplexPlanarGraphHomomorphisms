module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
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
public import Mathlib.Algebra.BigOperators.Associated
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
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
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
# The common positive power of the lift

Lemma 20.1: a nonzero coefficient
vector on distinct positive levels gives `∑_a p_a L_a^k ≠ 0` for every
sufficiently large `k`, by division by the largest level with nonzero
coefficient. Hence finitely many nonzero vectors have a common positive `k`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open Filter Topology
open scoped BigOperators

variable {n : ℕ}

/-- Lemma 20.1: a nonzero vector of coefficients on distinct positive levels
has nonzero power sums at all large exponents. -/
theorem eventually_powerSum_ne_zero (L : Fin n → ℝ) (pos : ∀ a, 0 < L a)
    (inj : Function.Injective L) (p : Fin n → ℂ) (hp : p ≠ 0) :
    ∀ᶠ k in atTop, ∑ a, p a * (L a : ℂ) ^ k ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun a => p a ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hp
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨top, htop, hmax⟩ := S.exists_max_image L hS
  have ptop : p top ≠ 0 := (Finset.mem_filter.mp htop).2
  have Ltop : (L top : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos top).ne'
  let z : Fin n → ℂ := fun a => (L a : ℂ) / (L top : ℂ)
  let g : Fin n → ℂ := fun a => if a = top then p a else 0
  have term : ∀ a, Tendsto (fun k : ℕ => p a * z a ^ k) atTop (𝓝 (g a)) := by
    intro a
    by_cases hat : a = top
    · subst hat
      have : (fun k : ℕ => p a * z a ^ k) = fun _ => p a := by
        funext k
        simp [z, div_self Ltop]
      rw [this]
      simp only [g, ite_true]
      exact tendsto_const_nhds
    · simp only [g, hat, ite_false]
      by_cases hpa : p a = 0
      · simp only [hpa, zero_mul]
        exact tendsto_const_nhds
      · have lt : L a < L top := by
          have le := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩)
          exact lt_of_le_of_ne le (fun h => hat (inj h))
        have norm : ‖z a‖ < 1 := by
          simp only [z, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (pos a), abs_of_pos (pos top)]
          exact (div_lt_one (pos top)).mpr lt
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm).const_mul (p a)
  have total : Tendsto (fun k : ℕ => ∑ a, p a * z a ^ k) atTop (𝓝 (∑ a, g a)) :=
    tendsto_finsetSum _ fun a _ => term a
  have sumg : ∑ a, g a = p top := by simp [g]
  rw [sumg] at total
  filter_upwards [total.eventually_ne ptop] with k hk
  have expand : ∑ a, p a * (L a : ℂ) ^ k = (L top : ℂ) ^ k * ∑ a, p a * z a ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [z, div_pow]
    field_simp [pow_ne_zero k Ltop]
  rw [expand]
  exact mul_ne_zero (pow_ne_zero k Ltop) hk

end SymPlGH.Structure

end
