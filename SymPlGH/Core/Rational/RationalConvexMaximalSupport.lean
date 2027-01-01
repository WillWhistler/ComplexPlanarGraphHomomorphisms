module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.Linarith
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Order.Interval.Set.Monoid
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Maximal common support of a rational convex feasibility set

For a nonempty convex set of nonnegative rational vectors on a finite
coordinate set, one rational feasible point is positive in exactly
the coordinates that can be positive at any feasible point.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- A convex rational feasibility set has one point whose positive
coordinates are the union of all feasible positive coordinates. -/
theorem rationalConvex_maximalCommonSupport
    (S : Set (ι → ℚ)) (hconvex : Convex ℚ S)
    (hne : S.Nonempty)
    (hnonneg : ∀ x ∈ S, ∀ i, 0 ≤ x i) :
    ∃ x ∈ S, ∀ i,
      (0 < x i ↔ ∃ y ∈ S, 0 < y i) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let choice : ι → (ι → ℚ) := fun i =>
    if hi : ∃ x ∈ S, 0 < x i then Classical.choose hi else x₀
  have hchoice_mem (i : ι) : choice i ∈ S := by
    dsimp [choice]
    split_ifs with hi
    · exact (Classical.choose_spec hi).1
    · exact hx₀
  have hchoice_pos (i : ι) (hi : ∃ x ∈ S, 0 < x i) :
      0 < choice i i := by
    dsimp [choice]
    simp only [dite_eq_left hi]
    exact (Classical.choose_spec hi).2
  let z : Option ι → (ι → ℚ) := fun k =>
    match k with
    | none => x₀
    | some i => choice i
  have hz_mem (k : Option ι) : z k ∈ S := by
    cases k with
    | none => exact hx₀
    | some i => exact hchoice_mem i
  let x : ι → ℚ :=
    Finset.univ.centerMass (fun _ : Option ι => (1 : ℚ)) z
  have hx : x ∈ S := by
    apply hconvex.centerMass_mem
    · intro k hk
      norm_num
    · simp
      positivity
    · intro k hk
      exact hz_mem k
  refine ⟨x, hx, ?_⟩
  intro i
  constructor
  · intro hxi
    exact ⟨x, hx, hxi⟩
  · intro hi
    have hznonneg : ∀ k ∈ (Finset.univ : Finset (Option ι)),
        0 ≤ z k i := by
      intro k hk
      exact hnonneg (z k) (hz_mem k) i
    have hsum : 0 < ∑ k : Option ι, z k i := by
      apply Finset.sum_pos' hznonneg
      exact ⟨some i, Finset.mem_univ _, hchoice_pos i hi⟩
    have hcard : 0 < (Fintype.card (Option ι) : ℚ) := by
      exact_mod_cast Fintype.card_pos
    have hxcoord : x i =
        (Fintype.card (Option ι) : ℚ)⁻¹ *
          ∑ k : Option ι, z k i := by
      simp [x, Finset.centerMass, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      ring
    rw [hxcoord]
    exact mul_pos (inv_pos.mpr hcard) hsum

/-- The same maximal-support point exists for a rational linear
equality system with nonnegative coordinates. The map may represent
any finite matrix of BLP or CBLP constraints. -/
theorem rationalLinearFeasible_maximalCommonSupport
    {κ : Type*}
    (A : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ)
    (hne : ∃ x : ι → ℚ, A x = b ∧ ∀ i, 0 ≤ x i) :
    ∃ x : ι → ℚ,
      A x = b ∧ (∀ i, 0 ≤ x i) ∧
      ∀ i, (0 < x i ↔
        ∃ y : ι → ℚ,
          A y = b ∧ (∀ j, 0 ≤ y j) ∧ 0 < y i) := by
  let S : Set (ι → ℚ) :=
    {x | A x = b ∧ ∀ i, 0 ≤ x i}
  have hconvex : Convex ℚ S := by
    apply convex_iff_add_mem.mpr
    intro x hx y hy a c ha hc hac
    change A x = b ∧ (∀ i, 0 ≤ x i) at hx
    change A y = b ∧ (∀ i, 0 ≤ y i) at hy
    change A (a • x + c • y) = b ∧
      (∀ i, 0 ≤ (a • x + c • y) i)
    constructor
    · rw [map_add, map_smul, map_smul, hx.1, hy.1,
        ← add_smul, hac, one_smul]
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.2 i))
        (mul_nonneg hc (hy.2 i))
  have hSnonempty : S.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx⟩
  obtain ⟨x, hx, hsupport⟩ :=
    rationalConvex_maximalCommonSupport S hconvex hSnonempty
      (fun x hx => hx.2)
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro i
  constructor
  · intro hi
    obtain ⟨y, hy, hpos⟩ := (hsupport i).mp hi
    exact ⟨y, hy.1, hy.2, hpos⟩
  · rintro ⟨y, hyA, hyNonneg, hpos⟩
    exact (hsupport i).mpr ⟨y, ⟨hyA, hyNonneg⟩, hpos⟩

omit [Fintype ι] in
/-- A maximal-support point detects whether a nonnegative selective
coordinate sum can be positive anywhere in the feasible set. -/
theorem maximalCommonSupport_selectedSum_pos_iff
    (S : Set (ι → ℚ))
    (hnonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i)
    (x : ι → ℚ) (hx : x ∈ S)
    (hmax : ∀ i,
      0 < x i ↔ ∃ y ∈ S, 0 < y i)
    (selected : Finset ι) :
    0 < ∑ i ∈ selected, x i ↔
      ∃ y ∈ S, 0 < ∑ i ∈ selected, y i := by
  constructor
  · intro hsum
    exact ⟨x, hx, hsum⟩
  · rintro ⟨y, hy, hsum⟩
    have hycoord : ∃ i ∈ selected, 0 < y i :=
      (Finset.sum_pos_iff_of_nonneg
        (fun i hi => hnonneg y hy i)).mp hsum
    obtain ⟨i, hi, hpos⟩ := hycoord
    apply (Finset.sum_pos_iff_of_nonneg
      (fun j hj => hnonneg x hx j)).mpr
    exact ⟨i, hi, (hmax i).mpr ⟨y, hy, hpos⟩⟩

/-- Normalized nonnegative rational LP variables already satisfy the
unit upper bounds expected by the bounded integer-equality solver. -/
theorem normalizedNonnegative_le_one
    (x : ι → ℚ)
    (hnonneg : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1)
    (i : ι) : x i ≤ 1 := by
  have hrest : 0 ≤
      ∑ j ∈ (Finset.univ : Finset ι).erase i, x j :=
    Finset.sum_nonneg fun j hj => hnonneg j
  have hsplit :
      x i + ∑ j ∈ (Finset.univ : Finset ι).erase i,
        x j = 1 := by
    rw [Finset.add_sum_erase Finset.univ x
      (Finset.mem_univ i)]
    exact hsum
  linarith

end SymPlGH.Core
