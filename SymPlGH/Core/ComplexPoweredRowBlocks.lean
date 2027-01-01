module

public import SymPlGH.Core.ComplexBlockOrthogonality
public import SymPlGH.Core.RelativeRowPhaseFromBlockPowers

/-!
# Block orthogonality on entrywise powers

A positive power preserves each positive magnitude class. Thus the
block-orthogonality equation for powered rows is exactly a power sum
of their original Hermitian products. This is the row calculation in
Liu–Meng, arXiv:2608.14845, Lemma 8.2.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι]

/-- The powered products over the entries of maximal norm sum to zero. -/
theorem complex_poweredBlockOrthogonal_sum
    (first second : ι → ℂ)
    (radius : ℝ) (hradius : 0 < radius)
    (power : ℕ) (hpower : 0 < power)
    (horth : ComplexBlockOrthogonal
      (fun i => first i ^ power)
      (fun i => second i ^ power)) :
    (∑ i : ι,
      if ‖first i‖ = radius then
        (first i * star (second i)) ^ power
      else 0) = 0 := by
  have hlevel := horth (radius ^ power)
    (pow_pos hradius power)
  simpa only [norm_pow, ← mul_pow, star_pow,
    (pow_left_inj₀ (norm_nonneg (first _))
      (le_of_lt hradius) hpower.ne').symm] using hlevel

/-- If every powered row pair is proportional or block-orthogonal,
one fixed original magnitude block satisfies the bounded alternative
needed for the finite power-sum argument. -/
theorem complex_poweredBlock_alternative
    (first second : ι → ℂ)
    (radius : ℝ) (hradius : 0 < radius)
    (block support : Finset ι)
    (hblock : block = Finset.univ.filter
      (fun i => ‖first i‖ = radius))
    (bound : ℕ)
    (hrows : ∀ power : ℕ, 0 < power → power ≤ bound →
      (∃ scalar : ℂ,
        ∀ i ∈ support,
          second i ^ power = scalar * first i ^ power) ∨
      ComplexBlockOrthogonal
        (fun i => first i ^ power)
        (fun i => second i ^ power)) :
    ∀ power : ℕ, 0 < power → power ≤ bound →
      (∃ scalar : ℂ,
        ∀ i ∈ support,
          second i ^ power = scalar * first i ^ power) ∨
      (∑ i ∈ block,
        (first i * star (second i)) ^ power) = 0 := by
  intro power hpower hbound
  rcases hrows power hpower hbound with hprop | horth
  · exact Or.inl hprop
  · right
    have hsum := complex_poweredBlockOrthogonal_sum
      first second radius hradius power hpower horth
    simpa only [hblock, Finset.sum_filter] using hsum

end SymPlGH
