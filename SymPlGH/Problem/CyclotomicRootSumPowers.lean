module

public import SymPlGH.Problem.CyclotomicWeightActions
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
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
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Coprime powers of represented root sums

A rationally scaled sum of roots lifts to a cyclotomic field.
The same automorphism acts on both lifted sums and is injective,
so equality is preserved and reflected by a coprime power.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Cyclotomic

private theorem exists_cyclotomic_root_preimage {K : Type*} [Field K] {N : ℕ} [NeZero N]
    {ζ : K} (primitive : IsPrimitiveRoot ζ N) (embed : K →+* ℂ) {z : ℂ} (root : z ^ N = 1) :
    ∃ a : K, a ^ N = 1 ∧ embed a = z := by
  obtain ⟨k, _, read⟩ := (primitive.map_of_injective embed.injective).eq_pow_of_pow_eq_one root
  exact ⟨ζ ^ k, by rw [pow_right_comm, primitive.pow_eq_one, one_pow], (map_pow embed ζ k).trans read⟩

/-- The same coprime twist of two rationally scaled root sums
preserves and reflects their equality in the complex field. -/
theorem coprimeRootSum_powers_eq_iff {I J : Type*} [Fintype I] [Fintype J]
    (period power : ℕ) (positive : 0 < period) (coprime : power.Coprime period)
    (leftScale rightScale : ℚ) (left : I → ℂ) (right : J → ℂ)
    (leftRoots : ∀ i, left i ^ period = 1) (rightRoots : ∀ j, right j ^ period = 1) :
    (leftScale : ℂ) * (∑ i, left i ^ power) = (rightScale : ℂ) * (∑ j, right j ^ power) ↔
      (leftScale : ℂ) * (∑ i, left i) = (rightScale : ℂ) * (∑ j, right j) := by
  let K := CyclotomicField period ℚ
  let _ : NeZero period := NeZero.of_pos positive
  let _ : NeZero (period : ℚ) := ⟨by exact_mod_cast positive.ne'⟩
  let cyclo : IsCyclotomicExtension {period} ℚ K := CyclotomicField.isCyclotomicExtension period ℚ
  let _ : IsCyclotomicExtension {1 * period} ℚ K := by simpa only [one_mul] using cyclo
  let embed : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let ζ := IsCyclotomicExtension.zeta period ℚ K
  have primitive : IsPrimitiveRoot ζ period := IsCyclotomicExtension.zeta_spec period ℚ K
  obtain ⟨σ, _, acts⟩ := exists_cyclotomic_weight_action K 1 period power Nat.one_pos positive
    (Nat.coprime_one_left period) coprime
  have leftLift (i : I) : ∃ a : K, a ^ period = 1 ∧ embed a = left i :=
    exists_cyclotomic_root_preimage primitive embed (leftRoots i)
  have rightLift (j : J) : ∃ a : K, a ^ period = 1 ∧ embed a = right j :=
    exists_cyclotomic_root_preimage primitive embed (rightRoots j)
  choose f fRoot fRead using leftLift
  choose g gRoot gRead using rightLift
  let a := (leftScale : K) * ∑ i, f i
  let b := (rightScale : K) * ∑ j, g j
  have aRead : embed a = (leftScale : ℂ) * ∑ i, left i := by
    simp only [a, map_mul, map_ratCast, map_sum, fRead]
  have bRead : embed b = (rightScale : ℂ) * ∑ j, right j := by
    simp only [b, map_mul, map_ratCast, map_sum, gRead]
  have aTwist : embed (σ a) = (leftScale : ℂ) * ∑ i, left i ^ power := by
    simp only [a, map_mul, map_ratCast, map_sum, acts _ (fRoot _), map_pow, fRead]
  have bTwist : embed (σ b) = (rightScale : ℂ) * ∑ j, right j ^ power := by
    simp only [b, map_mul, map_ratCast, map_sum, acts _ (gRoot _), map_pow, gRead]
  rw [← aTwist, ← bTwist, ← aRead, ← bRead, embed.injective.eq_iff, embed.injective.eq_iff, σ.injective.eq_iff]

end SymPlGH.TwoSorted
