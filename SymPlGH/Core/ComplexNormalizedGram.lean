module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Normalized finite complex Gram entries

The analytic inequality and its equality case are independent of how a
matrix is obtained as a planar gadget. They are the Cauchy–Schwarz part
of the normalized Gram construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Squared Gram magnitude divided by the product of squared row norms.
The zero-denominator value follows Lean's total division convention. -/
def complexNormalizedGramRatio (x y : E) : ℝ :=
  ‖⟪x, y⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)

/-- The normalised Gram ratio is nonnegative. -/
theorem complexNormalizedGramRatio_nonneg (x y : E) :
    0 ≤ complexNormalizedGramRatio x y := by
  unfold complexNormalizedGramRatio
  exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The normalised Gram ratio is symmetric. -/
theorem complexNormalizedGramRatio_symm (x y : E) :
    complexNormalizedGramRatio x y = complexNormalizedGramRatio y x := by
  unfold complexNormalizedGramRatio
  rw [norm_inner_symm x y, mul_comm]

/-- The normalised Gram ratio is at most one. -/
theorem complexNormalizedGramRatio_le_one (x y : E) :
    complexNormalizedGramRatio x y ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    simp [complexNormalizedGramRatio]
  by_cases hy : y = 0
  · subst y
    simp [complexNormalizedGramRatio]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hden : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
  rw [complexNormalizedGramRatio, div_le_one hden]
  have hcs : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hinner : 0 ≤ ‖⟪x, y⟫_ℂ‖ := norm_nonneg _
  nlinarith [mul_nonneg (le_of_lt hxpos) (le_of_lt hypos)]

/-- For nonzero rows, maximal normalized Gram magnitude is exactly
complex proportionality. -/
theorem complexNormalizedGramRatio_eq_one_iff
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    complexNormalizedGramRatio x y = 1 ↔
      ∃ scalar : ℂ, scalar ≠ 0 ∧ y = scalar • x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hden : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
  constructor
  · intro h
    have hsquare : ‖⟪x, y⟫_ℂ‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
      rw [complexNormalizedGramRatio, div_eq_iff hden.ne'] at h
      nlinarith [h]
    have hnorm : ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by
      have hprodpos : 0 < ‖x‖ * ‖y‖ := mul_pos hxpos hypos
      nlinarith [norm_nonneg (⟪x, y⟫_ℂ)]
    exact (norm_inner_eq_norm_iff hx hy).mp hnorm
  · intro h
    have hnorm : ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ :=
      (norm_inner_eq_norm_iff hx hy).mpr h
    simp [complexNormalizedGramRatio, hnorm, mul_pow,
      ne_of_gt hden]

variable {ι κ : Type*} [Fintype κ]

/-- The normalized Gram ratio of two rows of a finite complex table. -/
def finiteComplexNormalizedGram (A : ι → κ → ℂ) (i j : ι) : ℝ :=
  complexNormalizedGramRatio
    (WithLp.toLp 2 (A i) : EuclideanSpace ℂ κ)
    (WithLp.toLp 2 (A j) : EuclideanSpace ℂ κ)

/-- The normalized Gram entries are nonnegative. -/
theorem finiteComplexNormalizedGram_nonneg (A : ι → κ → ℂ)
    (i j : ι) : 0 ≤ finiteComplexNormalizedGram A i j :=
  complexNormalizedGramRatio_nonneg _ _

/-- The normalized Gram matrix is symmetric. -/
theorem finiteComplexNormalizedGram_symm (A : ι → κ → ℂ)
    (i j : ι) :
    finiteComplexNormalizedGram A i j =
      finiteComplexNormalizedGram A j i :=
  complexNormalizedGramRatio_symm _ _

/-- The ratio in matrix-entry notation, with the ordinary Hermitian
Gram entry in the numerator. -/
theorem finiteComplexNormalizedGram_formula (A : ι → κ → ℂ)
    (i j : ι) :
    finiteComplexNormalizedGram A i j =
      ‖∑ k, A i k * star (A j k)‖ ^ 2 /
        ((∑ k, ‖A i k‖ ^ 2) * (∑ k, ‖A j k‖ ^ 2)) := by
  unfold finiteComplexNormalizedGram complexNormalizedGramRatio
  rw [norm_inner_symm]
  simp only [EuclideanSpace.norm_sq_eq]
  rfl

/-- The normalized Gram entries are at most one. -/
theorem finiteComplexNormalizedGram_le_one (A : ι → κ → ℂ)
    (i j : ι) : finiteComplexNormalizedGram A i j ≤ 1 :=
  complexNormalizedGramRatio_le_one _ _

/-- Equality detects precisely the proportional rows of a finite
complex table, with a nonzero scalar. -/
theorem finiteComplexNormalizedGram_eq_one_iff
    (A : ι → κ → ℂ) (i j : ι)
    (hi : ∃ k, A i k ≠ 0) (hj : ∃ k, A j k ≠ 0) :
    finiteComplexNormalizedGram A i j = 1 ↔
      ∃ scalar : ℂ, scalar ≠ 0 ∧
        ∀ k, A j k = scalar * A i k := by
  let x : EuclideanSpace ℂ κ := WithLp.toLp 2 (A i)
  let y : EuclideanSpace ℂ κ := WithLp.toLp 2 (A j)
  have hx : x ≠ 0 := by
    obtain ⟨k, hk⟩ := hi
    intro hzero
    apply hk
    exact congrArg (fun v : EuclideanSpace ℂ κ => v k) hzero
  have hy : y ≠ 0 := by
    obtain ⟨k, hk⟩ := hj
    intro hzero
    apply hk
    exact congrArg (fun v : EuclideanSpace ℂ κ => v k) hzero
  rw [finiteComplexNormalizedGram,
    complexNormalizedGramRatio_eq_one_iff x y hx hy]
  constructor
  · rintro ⟨scalar, hscalar, hrow⟩
    refine ⟨scalar, hscalar, ?_⟩
    intro k
    exact congrArg (fun v : EuclideanSpace ℂ κ => v k) hrow
  · rintro ⟨scalar, hscalar, hrow⟩
    refine ⟨scalar, hscalar, ?_⟩
    ext k
    exact hrow k

end SymPlGH
