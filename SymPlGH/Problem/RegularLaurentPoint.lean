module

public import SymPlGH.Problem.AmplitudeRegularizedQuery
public import SymPlGH.Problem.CoherentAmplitudeSeparation
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# A regular Laurent amplitude base for every positive degree

Separate the finite exponent roster by one integer functional. A
single integer larger than the finite coefficient bounds then makes
the greatest active exponent dominate at every positive degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

private theorem exists_dominating_integer_base
    {R I : Type} [Fintype R] [Fintype I]
    (coefficient : R → I → ℂ) (exponent : I → ℤ) (distinct : Function.Injective exponent) :
    ∃ t : ℕ, 1 < t ∧ ∀ r n, 0 < n → (∃ i, coefficient r i ≠ 0) →
      ∑ i, coefficient r i * ((t : ℂ) ^ exponent i) ^ n ≠ 0 := by
  let total (r : R) := ∑ i, ‖coefficient r i‖
  let ratio (p : R × I) := total p.1 / ‖coefficient p.1 p.2‖
  let bound := ∑ p : R × I, ratio p
  have ratioNonneg (p : R × I) : 0 ≤ ratio p :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  obtain ⟨t, tLarge⟩ := exists_nat_gt (max 1 bound)
  have tOne : (1 : ℝ) < t := (le_max_left _ _).trans_lt tLarge
  have tPos : (0 : ℝ) < t := zero_lt_one.trans tOne
  have tLive : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.cast_pos.mp tPos).ne')
  refine ⟨t, by exact_mod_cast tOne, fun r n nPos active => ?_⟩
  let support := Finset.univ.filter (fun i => coefficient r i ≠ 0)
  have inhabited : support.Nonempty := by
    obtain ⟨i, hi⟩ := active
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨pivot, pivotMem, maximal⟩ := Finset.exists_max_image support exponent inhabited
  have pivotLive := (Finset.mem_filter.mp pivotMem).2
  have ratioLt : total r / ‖coefficient r pivot‖ < (t : ℝ) := by
    have h := Finset.single_le_sum (f := ratio) (fun p _ => ratioNonneg p)
      (Finset.mem_univ (r, pivot))
    exact h.trans_lt ((le_max_right _ _).trans_lt tLarge)
  have totalLt : total r / (t : ℝ) < ‖coefficient r pivot‖ := by
    apply (div_lt_iff₀ tPos).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ (norm_pos_iff.mpr pivotLive)).mp ratioLt
  let normalized (i : I) := coefficient r i * ((t : ℂ) ^ (exponent i - exponent pivot)) ^ n
  have factor : (∑ i, coefficient r i * ((t : ℂ) ^ exponent i) ^ n) =
      ((t : ℂ) ^ exponent pivot) ^ n * ∑ i, normalized i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold normalized
    rw [mul_left_comm, ← mul_pow, ← zpow_add₀ tLive,
      show exponent pivot + (exponent i - exponent pivot) = exponent i by omega]
  have pivotRead : normalized pivot = coefficient r pivot := by simp [normalized]
  have other (i : I) (hi : i ∈ Finset.univ.erase pivot) :
      ‖normalized i‖ ≤ ‖coefficient r i‖ / (t : ℝ) := by
    by_cases live : coefficient r i = 0
    · simp [normalized, live]
    have le := maximal i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, live⟩)
    have ne : exponent i ≠ exponent pivot := fun h => (Finset.mem_erase.mp hi).1 (distinct h)
    have lt := lt_of_le_of_ne le ne
    have exponentLe : (exponent i - exponent pivot) * (n : ℤ) ≤ -1 := by
      have b := mul_le_mul_of_nonneg_right
        (show exponent i - exponent pivot ≤ -1 by omega) (show (0 : ℤ) ≤ n by exact_mod_cast Nat.zero_le n)
      rw [neg_one_mul] at b
      omega
    have normBound : ‖((t : ℂ) ^ (exponent i - exponent pivot)) ^ n‖ ≤ (t : ℝ)⁻¹ := by
      rw [← zpow_natCast, ← zpow_mul, norm_zpow, Complex.norm_natCast, ← zpow_neg_one]
      exact zpow_le_zpow_right₀ tOne.le exponentLe
    unfold normalized
    rw [norm_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left normBound (norm_nonneg _)
  let rest := ∑ i ∈ Finset.univ.erase pivot, normalized i
  have small : ‖rest‖ < ‖coefficient r pivot‖ := calc
    _ ≤ ∑ i ∈ Finset.univ.erase pivot, ‖normalized i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ.erase pivot, ‖coefficient r i‖ / (t : ℝ) := Finset.sum_le_sum other
    _ ≤ total r / (t : ℝ) := by
      unfold total
      rw [Finset.sum_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => div_nonneg (norm_nonneg _) tPos.le)
    _ < ‖coefficient r pivot‖ := totalLt
  rw [factor]
  apply mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ tLive))
  intro vanishes
  have read := Finset.sum_erase_add Finset.univ normalized (Finset.mem_univ pivot)
  rw [vanishes, pivotRead] at read
  have opposite : rest = -coefficient r pivot := eq_neg_iff_add_eq_zero.mpr read
  rw [opposite, norm_neg] at small
  exact lt_irrefl _ small

/-- One Laurent point in the original exact field makes every active
finite profile nonzero at all positive degrees. -/
theorem exists_regularLaurentPoint
    {K J I R : Type} [Field K] [CharZero K] [Fintype J] [Fintype I] [Fintype R]
    (embed : K →+* ℂ) (coefficient : R → I → K)
    (exponents : I → J → Multiplicative ℤ) (distinct : Function.Injective exponents) :
    ∃ z : J → Kˣ, ∀ r n, 0 < n → (∃ i, coefficient r i ≠ 0) →
      ∑ i, coefficient r i * (laurentValue z (exponents i)) ^ n ≠ 0 := by
  obtain ⟨ℓ, _, separates⟩ := exists_coherentSeparatingLaurentFunctional
    (fun i : Fin 0 => i.elim0) exponents (fun _ => 0) (fun i => i.elim0)
  let degree i := laurentAlongWeight ℓ (exponents i)
  have separated : Function.Injective degree :=
    fun i j eq => distinct ((separates i j).mp eq)
  obtain ⟨t, tOne, dominates⟩ := exists_dominating_integer_base
    (fun r i => embed (coefficient r i)) degree separated
  let T : Kˣ := Units.mk0 (t : K) (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨fun j => T ^ ℓ j, fun r n nPos live zero => ?_⟩
  apply dominates r n nPos
  · obtain ⟨i, hi⟩ := live
    exact ⟨i, (map_ne_zero embed).mpr hi⟩
  · have h := congrArg embed zero
    simpa only [map_sum, map_mul, map_pow, map_zero, laurentValue_monomial,
      map_zpow₀, degree, T, Units.val_mk0, map_natCast] using h

end SymPlGH.TwoSorted

namespace SymPlGH.GHStatement

open SymPlGH.TwoSorted (exists_regularLaurentPoint laurentValue)
open scoped BigOperators Classical

end SymPlGH.GHStatement
