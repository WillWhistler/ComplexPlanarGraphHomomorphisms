module

public import SymPlGH.Core.Finite.FiniteGeneratedSubgroupSUnits
public import SymPlGH.Core.Finite.FiniteUnitEquationPowerSums

/-!
# Number-field S-unit equation setup

The exact qualitative arithmetic theorem needed after the finite-rank
reduction is recorded as a proposition.  The proved lemmas below set up
its places: outside `S`, the normalized finite-place absolute value of
an `S`-unit is one, and the product formula therefore has finite-place
support contained in `S`.
-/

@[expose] public section

namespace SymPlGH
namespace UnitEquation

open scoped NumberField
open IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K]

/-- An `S`-unit has normalized finite-place absolute value one outside
`S`.  This bridges the valuation definition of `S.unit` to Mathlib's
number-field product formula. -/
theorem finitePlace_apply_eq_one_of_mem_sUnit
    (S : Set (HeightOneSpectrum (𝓞 K))) (u : Kˣ)
    (hu : u ∈ S.unit K) (w : NumberField.FinitePlace K)
    (hw : w.maximalIdeal ∉ S) : w (u : K) = 1 := by
  have hv : w.maximalIdeal.valuation K (u : K) = 1 := hu w.maximalIdeal hw
  rw [← w.norm_embedding_eq (u : K), NumberField.FinitePlace.norm_embedding']
  simp [hv]

/-- The finite places above a set of prime ideals. -/
def finitePlacesOver (S : Set (HeightOneSpectrum (𝓞 K))) :
    Set (NumberField.FinitePlace K) :=
  {w | w.maximalIdeal ∈ S}

/-- Finitely many places lie over a finite set of primes. -/
theorem finitePlacesOver_finite
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    (finitePlacesOver K S).Finite := by
  exact hS.preimage (fun _ _ _ _ heq =>
    NumberField.FinitePlace.maximalIdeal_injective heq)

/-- At every finite place outside `S`, an `S`-unit contributes no factor
to the finite-place product. -/
theorem finitePlace_mulSupport_subset_of_mem_sUnit
    (S : Set (HeightOneSpectrum (𝓞 K))) (u : Kˣ)
    (hu : u ∈ S.unit K) :
    (fun w : NumberField.FinitePlace K => w (u : K)).mulSupport ⊆
      finitePlacesOver K S := by
  intro w hw
  by_contra hnot
  change w.maximalIdeal ∉ S at hnot
  change w (u : K) ≠ 1 at hw
  exact hw (finitePlace_apply_eq_one_of_mem_sUnit K S u hu w hnot)

/-- Product formula localized to the finite set `S`: all finite-place
factors outside `S` disappear.  This is the balance of places used in
the height setup of ESS §7. -/
theorem sUnit_localized_product_formula
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (u : Kˣ) (hu : u ∈ S.unit K) :
    (∏ w : NumberField.InfinitePlace K, w (u : K) ^ w.mult) *
      ∏ w ∈ (finitePlacesOver_finite K S hS).toFinset, w (u : K) = 1 := by
  have hlocal := finprod_eq_prod_of_mulSupport_subset_of_finite
    (fun w : NumberField.FinitePlace K => w (u : K))
    (finitePlace_mulSupport_subset_of_mem_sUnit K S u hu)
    (finitePlacesOver_finite K S hS)
  rw [← hlocal]
  exact NumberField.prod_abs_eq_one (Units.ne_zero u)

/-- The zero-sum relation among the logarithms of all relevant places.
For a generator of the multiplicative group, these logarithms are the
coefficients `αᵢⱼᵥ` in ESS §7. -/
theorem sUnit_localized_log_balance
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (u : Kˣ) (hu : u ∈ S.unit K) :
    (∑ w : NumberField.InfinitePlace K,
        (w.mult : ℝ) * Real.log (w (u : K))) +
      ∑ w ∈ (finitePlacesOver_finite K S hS).toFinset,
        Real.log (w (u : K)) = 0 := by
  have hprod := sUnit_localized_product_formula K S hS u hu
  have hA : (∏ w : NumberField.InfinitePlace K,
      w (u : K) ^ w.mult) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact zero_ne_one hprod
  have hB : (∏ w ∈ (finitePlacesOver_finite K S hS).toFinset,
      w (u : K)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact zero_ne_one hprod
  have hlog := congrArg Real.log hprod
  rw [Real.log_mul hA hB, Real.log_one] at hlog
  rw [Real.log_prod (by
      intro w _
      exact pow_ne_zero _ ((NumberField.InfinitePlace.pos_iff.mpr
        (Units.ne_zero u)).ne'))] at hlog
  rw [Real.log_prod (by
      intro w _
      exact (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero u)).ne')] at hlog
  simpa only [Real.log_pow] using hlog

end UnitEquation
end SymPlGH
