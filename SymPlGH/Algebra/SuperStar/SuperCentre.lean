module

public import SymPlGH.Algebra.SuperStar.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# The supercentre of a graded-simple superalgebra is the scalars

Section 15 (the letter algebras are graded-simple on a verifying
component) and Lemma 15.21 (graded-simple blocks).

* `GradedSimple`: every two-sided ideal stable under the parity is `⊥` or `⊤`.
* `γ_u`: the unit is even.
* `eq_smul_unit_of_supercentral`: in a graded-simple algebra, an element `t` with `y t = t y`
  for even `y` and `y t = (γ t) y` for odd `y` (the supercentre) is a multiple of the unit. The
  even part `t₀` is central and even, so for an eigenvalue `λ` of its left multiplication the
  range of `t₀ - λ` is a proper graded ideal; the odd part `t₁` squares to zero, so its range is a
  proper graded ideal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace FinSuperStarAlgebra

variable (A : FinSuperStarAlgebra)

/-- Graded-simple: every two-sided ideal stable under the parity is `⊥` or `⊤`. -/
def GradedSimple : Prop :=
  ∀ I : Submodule ℂ (Fin A.N → ℂ), (∀ x ∈ I, ∀ y, A.mul y x ∈ I) → (∀ x ∈ I, ∀ y, A.mul x y ∈ I) →
    (∀ x ∈ I, A.γ *ᵥ x ∈ I) → I = ⊥ ∨ I = ⊤

variable {A}

/-- The grading fixes the unit. -/
theorem γ_u : A.γ *ᵥ A.u = A.u := by
  have left : ∀ x, A.mul (A.γ *ᵥ A.u) x = x := by
    intro x
    have h := A.γ_mul A.u (A.γ *ᵥ x)
    rw [one_mul', γ_γ] at h
    exact h.symm
  rw [← mul_one' (A.γ *ᵥ A.u), left]

/-- Left multiplication as a linear map. -/
def mulLeft (x : Fin A.N → ℂ) : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) where
  toFun y := A.mul x y
  map_add' := A.mul_add x
  map_smul' c y := A.mul_smul c x y

/-- **The supercentre of a graded-simple algebra is `ℂ 1`.** -/
theorem eq_smul_unit_of_supercentral (hA : A.GradedSimple) {t : Fin A.N → ℂ}
    (even : ∀ y, A.γ *ᵥ y = y → A.mul y t = A.mul t y)
    (odd : ∀ y, A.γ *ᵥ y = -y → A.mul y t = A.mul (A.γ *ᵥ t) y) :
    ∃ c : ℂ, t = c • A.u := by
  set t₀ := (1 / 2 : ℂ) • (t + A.γ *ᵥ t) with ht₀
  set t₁ := (1 / 2 : ℂ) • (t - A.γ *ᵥ t) with ht₁
  have tsum : t = t₀ + t₁ := by
    rw [ht₀, ht₁, ← smul_add]; ext i; simp; ring
  have γt₀ : A.γ *ᵥ t₀ = t₀ := by
    rw [ht₀, mulVec_smul, mulVec_add, γ_γ, add_comm]
  have γt₁ : A.γ *ᵥ t₁ = -t₁ := by
    rw [ht₁, mulVec_smul, mulVec_sub, γ_γ, ← smul_neg, neg_sub]
  clear_value t₀ t₁
  -- parts of an arbitrary `y`
  have split (y : Fin A.N → ℂ) : y = (1 / 2 : ℂ) • (y + A.γ *ᵥ y) + (1 / 2 : ℂ) • (y - A.γ *ᵥ y) := by
    rw [← smul_add]; ext i; simp; ring
  have evenPart (y : Fin A.N → ℂ) : A.γ *ᵥ ((1 / 2 : ℂ) • (y + A.γ *ᵥ y)) = (1 / 2 : ℂ) • (y + A.γ *ᵥ y) := by
    rw [mulVec_smul, mulVec_add, γ_γ, add_comm]
  have oddPart (y : Fin A.N → ℂ) :
      A.γ *ᵥ ((1 / 2 : ℂ) • (y - A.γ *ᵥ y)) = -((1 / 2 : ℂ) • (y - A.γ *ᵥ y)) := by
    rw [mulVec_smul, mulVec_sub, γ_γ, ← smul_neg, neg_sub]
  -- relations for the parts of `t`
  have evenγ (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = y) : A.mul y (A.γ *ᵥ t) = A.mul (A.γ *ᵥ t) y := by
    have := congrArg (A.γ *ᵥ ·) (even y hy)
    simp only [γ_mul, hy] at this
    exact this
  have oddγ (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = -y) : A.mul y (A.γ *ᵥ t) = A.mul t y := by
    have := congrArg (A.γ *ᵥ ·) (odd y hy)
    simp only [γ_mul, hy, γ_γ] at this
    rw [neg_mul, mul_neg] at this
    exact neg_injective this
  have t₀even (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = y) : A.mul y t₀ = A.mul t₀ y := by
    rw [ht₀, mul_smul, smul_mul, mul_add, add_mul, even y hy, evenγ y hy]
  have t₀odd (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = -y) : A.mul y t₀ = A.mul t₀ y := by
    rw [ht₀, mul_smul, smul_mul, mul_add, add_mul, odd y hy, oddγ y hy, add_comm]
  have t₁even (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = y) : A.mul y t₁ = A.mul t₁ y := by
    rw [ht₁, mul_smul, smul_mul, mul_sub, sub_mul, even y hy, evenγ y hy]
  have t₁odd (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = -y) : A.mul y t₁ = -A.mul t₁ y := by
    rw [ht₁, mul_smul, smul_mul, mul_sub, sub_mul, odd y hy, oddγ y hy, ← smul_neg, neg_sub]
  -- `t₀` central, `t₁` supercentral in the form `y t₁ = t₁ (γ y)`
  have t₀central (y : Fin A.N → ℂ) : A.mul y t₀ = A.mul t₀ y := by
    rw [split y, add_mul, mul_add, t₀even _ (evenPart y), t₀odd _ (oddPart y)]
  have t₁super (y : Fin A.N → ℂ) : A.mul y t₁ = A.mul t₁ (A.γ *ᵥ y) := by
    conv_lhs => rw [split y]
    conv_rhs => rw [split y]
    rw [add_mul, t₁even _ (evenPart y), t₁odd _ (oddPart y), mulVec_add, evenPart, oddPart,
      mul_add, mul_neg, sub_eq_add_neg]
  -- the odd part vanishes
  have t₁sq : A.mul t₁ t₁ = 0 := by
    have h := t₁super t₁
    rw [γt₁, mul_neg] at h
    have : (2 : ℂ) • A.mul t₁ t₁ = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have t₁zero : t₁ = 0 := by
    let I := LinearMap.range (mulLeft t₁)
    have mem (y : Fin A.N → ℂ) : A.mul t₁ y ∈ I := ⟨y, rfl⟩
    rcases hA I
      (by rintro _ ⟨y, rfl⟩ w
          change A.mul w (A.mul t₁ y) ∈ I
          rw [← mul_assoc', t₁super, mul_assoc']; exact mem _)
      (by rintro _ ⟨y, rfl⟩ w
          change A.mul (A.mul t₁ y) w ∈ I
          rw [mul_assoc']; exact mem _)
      (by rintro _ ⟨y, rfl⟩
          change A.γ *ᵥ A.mul t₁ y ∈ I
          rw [γ_mul, γt₁, neg_mul, ← mul_neg]; exact mem _) with h | h
    · have : A.mul t₁ A.u ∈ I := mem _
      rw [h, mul_one'] at this
      exact (Submodule.mem_bot ℂ).mp this
    · obtain ⟨y, hy⟩ : A.u ∈ I := h ▸ Submodule.mem_top
      change A.mul t₁ y = A.u at hy
      rw [← mul_one' t₁, ← hy, ← mul_assoc', t₁sq, zero_mul]
  -- the even part is a scalar
  by_cases hN : A.N = 0
  · refine ⟨0, ?_⟩
    funext i
    exact absurd i.isLt (by omega)
  have : Nontrivial (Fin A.N → ℂ) := by
    have : Nonempty (Fin A.N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    infer_instance
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (mulLeft (A := A) t₀)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  set c := t₀ - μ • A.u with hc
  have cmul (y : Fin A.N → ℂ) : A.mul c y = A.mul t₀ y - μ • y := by
    rw [hc, sub_mul, smul_mul, one_mul']
  have cv : A.mul c v = 0 := by
    rw [cmul]
    have := hv.apply_eq_smul
    change A.mul t₀ v = μ • v at this
    rw [this, sub_self]
  have γc : A.γ *ᵥ c = c := by rw [hc, mulVec_sub, mulVec_smul, γt₀, γ_u]
  have ccentral (y : Fin A.N → ℂ) : A.mul y c = A.mul c y := by
    rw [cmul, hc, mul_sub, mul_smul, mul_one', t₀central]
  let I := LinearMap.range (mulLeft c)
  have mem (y : Fin A.N → ℂ) : A.mul c y ∈ I := ⟨y, rfl⟩
  have czero : c = 0 := by
    rcases hA I
      (by rintro _ ⟨y, rfl⟩ w
          change A.mul w (A.mul c y) ∈ I
          rw [← mul_assoc', ccentral, mul_assoc']; exact mem _)
      (by rintro _ ⟨y, rfl⟩ w
          change A.mul (A.mul c y) w ∈ I
          rw [mul_assoc']; exact mem _)
      (by rintro _ ⟨y, rfl⟩
          change A.γ *ᵥ A.mul c y ∈ I
          rw [γ_mul, γc]; exact mem _) with h | h
    · have : A.mul c A.u ∈ I := mem _
      rw [h, mul_one'] at this
      exact (Submodule.mem_bot ℂ).mp this
    · exfalso
      have surj : Function.Surjective (mulLeft (A := A) c) := LinearMap.range_eq_top.mp h
      have inj := LinearMap.injective_iff_surjective.mpr surj
      exact hv.2 (inj (by change A.mul c v = A.mul c 0; rw [cv, mul_zero]))
  refine ⟨μ, ?_⟩
  rw [tsum, t₁zero, add_zero]
  exact sub_eq_zero.mp czero

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
