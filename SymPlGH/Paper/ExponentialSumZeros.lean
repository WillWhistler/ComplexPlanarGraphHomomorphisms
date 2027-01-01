module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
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
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.WithTopology

/-!
# Zeros of real exponential sums

A real function `τ ↦ ∑ᵢ rᵢ βᵢ^τ` with `n` nonzero coefficients `rᵢ` and distinct positive
bases `βᵢ` has at most `n - 1` real zeros. This is the fact on which the bound for the
exponent of the multiplicities of the block without magnitudes rests (Section 20.3).

The proof is by induction on `n`: dividing by `β₁^τ` keeps the zeros, and the derivative of
the quotient is a sum of the same kind with `n - 1` terms; between two zeros of a function
lies a zero of its derivative (Rolle). The sums are written with exponentials,
`β^τ = exp (log β * τ)`.

* `card_le_card_deriv_zeros_add_one`: a differentiable function with `m` zeros has a
  derivative with at least `m - 1` zeros.
* `card_zeros_lt_of_exp_sum`: the statement for `∑ᵢ rᵢ exp (eᵢ τ)` with distinct exponents.
* `card_zeros_lt_of_rpow_sum`: the statement for `∑ᵢ rᵢ βᵢ^τ` with distinct positive bases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ExponentialSums

open Real
open scoped BigOperators

/-- **Rolle, counted.** If a differentiable real function vanishes on a finite set `Z`, its
derivative vanishes on a finite set `W` with `|Z| ≤ |W| + 1`, each point of `W` lying below
some point of `Z`. -/
theorem exists_deriv_zeros_card {g : ℝ → ℝ} (hg : Differentiable ℝ g) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, g z = 0) :
    ∃ W : Finset ℝ, (∀ w ∈ W, deriv g w = 0) ∧ (∀ w ∈ W, ∃ z ∈ Z, w < z) ∧
      Z.card ≤ W.card + 1 := by
  induction Z using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a s hlt ih =>
    have hs : ∀ z ∈ s, g z = 0 := fun z hz => hZ z (Finset.mem_insert_of_mem hz)
    have ha : g a = 0 := hZ a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    obtain ⟨W, hW0, hWlt, hWc⟩ := ih hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    · set b := s.max' hne
      have hb : b ∈ s := s.max'_mem hne
      have hba : b < a := hlt b hb
      obtain ⟨w, hw, hdw⟩ := exists_deriv_eq_zero hba hg.continuous.continuousOn
        (by rw [hs b hb, ha])
      have hwW : w ∉ W := by
        intro hm
        obtain ⟨z, hz, hwz⟩ := hWlt w hm
        exact lt_irrefl w (lt_of_lt_of_le hwz ((s.le_max' z hz).trans hw.1.le))
      refine ⟨insert w W, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hdw
        · exact hW0 v hv
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨a, Finset.mem_insert_self a s, hw.2⟩
        · obtain ⟨z, hz, hvz⟩ := hWlt v hv
          exact ⟨z, Finset.mem_insert_of_mem hz, hvz⟩
      · rw [Finset.card_insert_of_notMem has, Finset.card_insert_of_notMem hwW]
        omega

/-- A differentiable real function with `m` zeros has a derivative with at least `m - 1`
zeros. -/
theorem card_le_card_deriv_zeros_add_one {g : ℝ → ℝ} (hg : Differentiable ℝ g) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, g z = 0) :
    ∃ W : Finset ℝ, (∀ w ∈ W, deriv g w = 0) ∧ Z.card ≤ W.card + 1 := by
  obtain ⟨W, h0, -, hc⟩ := exists_deriv_zeros_card hg Z hZ
  exact ⟨W, h0, hc⟩

/-- The derivative of `τ ↦ ∑ᵢ rᵢ exp (eᵢ τ)`. -/
theorem hasDerivAt_exp_sum {ι : Type*} (s : Finset ι) (e r : ι → ℝ) (τ : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ s, r i * exp (e i * t))
      (∑ i ∈ s, r i * e i * exp (e i * τ)) τ := by
  have h : ∀ i ∈ s, HasDerivAt (fun t => r i * exp (e i * t)) (r i * e i * exp (e i * τ)) τ := by
    intro i _
    have h1 : HasDerivAt (fun t => e i * t) (e i) τ := by
      simpa using (hasDerivAt_id τ).const_mul (e i)
    have h2 := (h1.exp).const_mul (r i)
    convert h2 using 1
    ring
  have := HasDerivAt.fun_sum h
  simpa using this

/-- **Zeros of an exponential sum.** If `s` is nonempty, the exponents `eᵢ` (`i ∈ s`) are
distinct and the coefficients `rᵢ` nonzero, then every finite set of zeros of
`τ ↦ ∑_{i ∈ s} rᵢ exp (eᵢ τ)` has fewer than `|s|` elements. -/
theorem card_zeros_lt_of_exp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (e : ι → ℝ) (he : Set.InjOn e s) (r : ι → ℝ) (hr : ∀ i ∈ s, r i ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ τ ∈ Z, ∑ i ∈ s, r i * exp (e i * τ) = 0) : Z.card < s.card := by
  induction s using Finset.strongInduction generalizing e r Z with
  | H s ih =>
    obtain ⟨i₀, hi₀⟩ := hs
    -- divide by `exp (e i₀ τ)`
    set e' : ι → ℝ := fun i => e i - e i₀
    set g : ℝ → ℝ := fun t => ∑ i ∈ s, r i * exp (e' i * t)
    have hgZ : ∀ τ ∈ Z, g τ = 0 := by
      intro τ hτ
      have hf := hZ τ hτ
      have : g τ = exp (-(e i₀ * τ)) * ∑ i ∈ s, r i * exp (e i * τ) := by
        simp only [g, e', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      rw [this, hf, mul_zero]
    have hgd : ∀ τ, HasDerivAt g (∑ i ∈ s, r i * e' i * exp (e' i * τ)) τ :=
      hasDerivAt_exp_sum s e' r
    have hgdiff : Differentiable ℝ g := fun τ => (hgd τ).differentiableAt
    obtain ⟨W, hW, hZW⟩ := card_le_card_deriv_zeros_add_one hgdiff Z hgZ
    set t := s.erase i₀
    rcases t.eq_empty_or_nonempty with ht | ht
    · -- one term: `g` is the nonzero constant `r i₀`
      have hs1 : s = {i₀} := by
        rw [← Finset.insert_erase hi₀]
        change insert i₀ t = {i₀}
        rw [ht]
        rfl
      have hZe : Z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ hτ
        have := hgZ τ hτ
        simp only [g, hs1, Finset.sum_singleton, e', sub_self, zero_mul, Real.exp_zero,
          mul_one] at this
        exact hr i₀ hi₀ this
      rw [hZe, hs1]
      simp
    · -- the derivative is a sum of the same kind over `s.erase i₀`
      have hWt : ∀ w ∈ W, ∑ i ∈ t, (r i * e' i) * exp (e' i * w) = 0 := by
        intro w hw
        have h := hW w hw
        rw [(hgd w).deriv, ← Finset.sum_erase_add s _ hi₀] at h
        simpa [e'] using h
      have he' : Set.InjOn e' t := by
        intro i hi j hj hij
        exact he (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
          (by simpa [e'] using hij)
      have hr' : ∀ i ∈ t, r i * e' i ≠ 0 := by
        intro i hi
        refine mul_ne_zero (hr i (Finset.mem_of_mem_erase hi)) ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp only [e', sub_ne_zero]
        exact fun h => hne (he (Finset.mem_of_mem_erase hi) hi₀ h)
      have hlt := ih t (Finset.erase_ssubset hi₀) ht e' he' (fun i => r i * e' i) hr' W hWt
      have hcard : t.card + 1 = s.card := Finset.card_erase_add_one hi₀
      omega

/-- **Zeros of a real exponential sum, with positive bases.** If `r₁, …, rₙ` are nonzero real
numbers and `β₁, …, βₙ` distinct positive numbers (`n ≥ 1`), the function
`τ ↦ ∑ᵢ rᵢ βᵢ^τ` of a real variable has at most `n - 1` zeros: every finite set of its zeros
has fewer than `n` elements. -/
theorem card_zeros_lt_of_rpow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (β : ι → ℝ) (hβ : ∀ i ∈ s, 0 < β i) (hinj : Set.InjOn β s) (r : ι → ℝ)
    (hr : ∀ i ∈ s, r i ≠ 0) (Z : Finset ℝ) (hZ : ∀ τ ∈ Z, ∑ i ∈ s, r i * β i ^ τ = 0) :
    Z.card < s.card := by
  refine card_zeros_lt_of_exp_sum s hs (fun i => Real.log (β i)) ?_ r hr Z ?_
  · intro i hi j hj hij
    exact hinj hi hj (Real.log_injOn_pos (Set.mem_Ioi.mpr (hβ i hi)) (Set.mem_Ioi.mpr (hβ j hj)) hij)
  · intro τ hτ
    rw [← hZ τ hτ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.rpow_def_of_pos (hβ i hi)]

end SymPlGH.Paper.ExponentialSums

end
