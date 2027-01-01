module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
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
public import Mathlib.Topology.WithTopology

@[expose] public section

open Filter
open scoped BigOperators

/-!
# Finite positive power sums

A nonzero finite sum of distinct positive real bases raised to a common
exponent is nonzero for all sufficiently large exponents. The same bound
works simultaneously for a finite family of coefficient tables.
-/

namespace SymPlGH.BridgeKernel

private theorem normalized_power_sum_limit
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (base : ι → ℝ) (σ : ι → ℂ) (j : ι)
    (hj : 0 < base j)
    (hother : ∀ i ≠ j, 0 ≤ base i ∧ base i < base j) :
    Tendsto (fun k : ℕ => ∑ i : ι, (((base i / base j : ℝ) : ℂ) ^ k) * σ i)
      atTop (nhds (σ j)) := by
  have hpoint (i : ι) :
      Tendsto (fun k : ℕ => (((base i / base j : ℝ) : ℂ) ^ k) * σ i)
        atTop (nhds (if i = j then σ i else 0)) := by
    by_cases hij : i = j
    · subst i
      simp [div_self (ne_of_gt hj)]
    · obtain ⟨hpos, hlt⟩ := hother i hij
      have hratio_nonneg : 0 ≤ base i / base j := div_nonneg hpos hj.le
      have hratio_lt : base i / base j < 1 := (div_lt_one hj).mpr hlt
      have hnorm : ‖(((base i / base j : ℝ) : ℂ))‖ < 1 := by
        calc
          ‖(((base i / base j : ℝ) : ℂ))‖ = |base i / base j| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          _ = base i / base j := abs_of_nonneg hratio_nonneg
          _ < 1 := hratio_lt
      have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
      simpa [hij] using hpow.mul_const (σ i)
  have hsum := tendsto_finsetSum (s := Finset.univ)
    (fun i _ => hpoint i)
  simpa [Finset.sum_ite_eq'] using hsum

/-- A nontrivial weighted power sum is nonzero for all large exponents. -/
theorem finite_power_sum_eventually_ne_zero
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (base : ι → ℝ) (σ : ι → ℂ) (j : ι)
    (hj : 0 < base j)
    (hother : ∀ i ≠ j, 0 ≤ base i ∧ base i < base j)
    (hσ : σ j ≠ 0) :
    ∀ᶠ k : ℕ in atTop,
      (∑ i : ι, ((base i : ℂ) ^ k) * σ i) ≠ 0 := by
  have hlim := normalized_power_sum_limit base σ j hj hother
  have hnorm := hlim.eventually_ne hσ
  have hj_ne : (base j : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hj)
  filter_upwards [hnorm] with k hk
  intro hzero
  have hfactor :
      (∑ i : ι, ((base i : ℂ) ^ k) * σ i) =
        ((base j : ℂ) ^ k) *
          (∑ i : ι, (((base i / base j : ℝ) : ℂ) ^ k) * σ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpoint : (base j : ℂ) * ((base i / base j : ℝ) : ℂ) =
        (base i : ℂ) := by
      rw [Complex.ofReal_div]
      field_simp [hj_ne]
    rw [← hpoint, mul_pow]
    ring
  rw [hfactor] at hzero
  exact hk ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hj_ne))

/-- A nontrivial weighted power sum over a finite set is nonzero for all large exponents. -/
theorem finite_power_sum_on_eventually_ne_zero
    {ι : Type} (s : Finset ι)
    (base : ι → ℝ) (σ : ι → ℂ) (j : ι)
    (hj_mem : j ∈ s) (hj_pos : 0 < base j)
    (hother : ∀ i ∈ s, i ≠ j → 0 ≤ base i ∧ base i < base j)
    (hσ : σ j ≠ 0) :
    ∀ᶠ k : ℕ in atTop,
      (∑ i ∈ s, ((base i : ℂ) ^ k) * σ i) ≠ 0 := by
  classical
  let : Fintype {i // i ∈ s} := Fintype.ofFinset s (fun _ => Iff.rfl)
  have hsub := finite_power_sum_eventually_ne_zero
    (fun i : {i // i ∈ s} => base i.val)
    (fun i : {i // i ∈ s} => σ i.val)
    ⟨j, hj_mem⟩ hj_pos
    (by
      intro i hi
      have hne : i.val ≠ j := by
        intro h
        apply hi
        exact Subtype.ext h
      exact hother i.val i.property hne)
    hσ
  filter_upwards [hsub] with k hk
  simpa only [Finset.sum_subtype s (fun x => Iff.rfl)
    (fun i => ((base i : ℂ) ^ k) * σ i)] using hk

/-- A nontrivial power sum with distinct positive bases is eventually nonzero. -/
theorem finite_distinct_positive_power_sum_eventually_ne_zero
    {ι : Type} (s : Finset ι)
    (base : ι → ℝ) (σ : ι → ℂ)
    (hpos : ∀ i ∈ s, 0 < base i)
    (hinj : Set.InjOn base (s : Set ι))
    (hnonzero : ∃ i ∈ s, σ i ≠ 0) :
    ∀ᶠ k : ℕ in atTop,
      (∑ i ∈ s, ((base i : ℂ) ^ k) * σ i) ≠ 0 := by
  classical
  let t : Finset ι := s.filter (fun i => σ i ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨i, hi, hσi⟩ := hnonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hσi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image t base ht
  have hj_s : j ∈ s := (Finset.mem_filter.mp hj).1
  have hj_σ : σ j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hother (i : ι) (hi : i ∈ t) (hij : i ≠ j) :
      0 ≤ base i ∧ base i < base j := by
    have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
    have hneq : base i ≠ base j := by
      intro heq
      exact hij (hinj hi_s hj_s heq)
    exact ⟨(hpos i hi_s).le, lt_of_le_of_ne (hmax i hi) hneq⟩
  have htail := finite_power_sum_on_eventually_ne_zero t base σ j
    hj (hpos j hj_s) hother hj_σ
  have heq (k : ℕ) :
      (∑ i ∈ s, ((base i : ℂ) ^ k) * σ i) =
        ∑ i ∈ t, ((base i : ℂ) ^ k) * σ i := by
    simp only [t, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hσi : σ i = 0
    · simp [hσi]
    · simp [hσi]
  filter_upwards [htail] with k hk
  rwa [heq]

end SymPlGH.BridgeKernel
