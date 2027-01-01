module

public import SymPlGH.Core.LogSeriesUniformRowAlgebra
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Tropical multiplication in a logarithmic series space

The maximum term bounds the exponential sum below, and the
number of terms times the maximum bounds it above. After
division by the scale these bounds give the max-plus product
in the same finite-dimensional logarithmic matrix space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Filter
open scoped Topology BigOperators Matrix

variable {I : Type} [Fintype I] [Nonempty I]

/-- The real max-plus product on a finite nonempty carrier. -/
def tropicalSeries (A B : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => Finset.univ.sup' Finset.univ_nonempty (fun z => A i z + B z j)

private theorem logSumExp_div_tendsto_max (u : I → ℝ) :
    Tendsto (fun t : ℝ => Real.log (∑ z, Real.exp (t * u z)) / t) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty u)) := by
  let maxValue := Finset.univ.sup' Finset.univ_nonempty u
  let n : ℝ := Fintype.card I
  have npositive : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have upper : Tendsto (fun t : ℝ => maxValue + Real.log n / t) atTop (𝓝 maxValue) := by
    have small : Tendsto (fun t : ℝ => Real.log n / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using tendsto_const_nhds.add small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t positive
    have ⟨i,inUniv,atMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    have compare : Real.exp (t * maxValue) ≤ ∑ z, Real.exp (t * u z) := by
      change Real.exp (t * Finset.univ.sup' Finset.univ_nonempty u) ≤ _
      rw [atMax]
      exact Finset.single_le_sum (fun z _ => (Real.exp_pos (t * u z)).le) inUniv
    have logLower := Real.log_le_log (Real.exp_pos _) compare
    rw [Real.log_exp] at logLower
    apply (le_div_iff₀ positive).mpr
    exact (mul_comm _ _).trans_le logLower
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t positive
    have compare : (∑ z, Real.exp (t * u z)) ≤ n * Real.exp (t * maxValue) := by
      calc
        _ ≤ ∑ _z : I, Real.exp (t * maxValue) := Finset.sum_le_sum (fun z mem =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.le_sup' u mem) positive.le))
        _ = _ := by simp only [n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have positiveSum : 0 < ∑ z, Real.exp (t * u z) :=
      Finset.sum_pos (fun z _ => Real.exp_pos (t * u z)) Finset.univ_nonempty
    have logUpper := Real.log_le_log positiveSum compare
    rw [Real.log_mul npositive.ne' (Real.exp_pos _).ne', Real.log_exp] at logUpper
    apply (div_le_iff₀ positive).mpr
    calc
      Real.log (∑ z, Real.exp (t * u z)) ≤ Real.log n + t * maxValue := logUpper
      _ = (maxValue + Real.log n / t) * t := by rw [add_mul, div_mul_cancel₀ _ positive.ne']; ring

/-- A real logarithmic matrix space stable under positive series
products also contains the literal max-plus products. -/
theorem tropicalSeries_mem_of_logExpSeries
    (V : Submodule ℝ (Matrix I I ℝ))
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    {A B : Matrix I I ℝ} (a : A ∈ V) (b : B ∈ V) :
    tropicalSeries A B ∈ V := by
  let samples (t : ℝ) := t⁻¹ • logOfExpSeries (t • A) (t • B)
  have within (t : ℝ) : samples t ∈ V :=
    V.smul_mem _ (series _ (V.smul_mem t a) _ (V.smul_mem t b))
  have limit : Tendsto samples atTop (𝓝 (tropicalSeries A B)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have same (t : ℝ) : samples t i j =
        Real.log (∑ z, Real.exp (t * (A i z + B z j))) / t := by
      simp only [samples, Matrix.smul_apply, smul_eq_mul, logOfExpSeries, Matrix.of_apply,
        mul_add, Real.exp_add, div_eq_mul_inv, mul_comm]
    exact (logSumExp_div_tendsto_max (fun z => A i z + B z j)).congr (fun t => (same t).symm)
  exact V.isClosed_of_finiteDimensional.mem_of_tendsto limit (.of_forall within)

end SymPlGH
