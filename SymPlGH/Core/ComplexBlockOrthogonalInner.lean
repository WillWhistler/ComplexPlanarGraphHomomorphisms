module

public import SymPlGH.Core.ComplexBlockOrthogonality
public import SymPlGH.Core.Finite.FiniteBiorthogonalRankBound

/-!
# Block orthogonality and finite Hermitian rank

The modulus-level equations imply ordinary Hermitian orthogonality.
Their diagonal pairing is nonzero for every nonzero complex row.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators Classical

/-- The Hermitian square norm of a nonzero complex row is nonzero. -/
theorem complex_row_self_pairing_ne_zero
    {ι : Type*} [Fintype ι]
    (row : ι → ℂ) (hrow : row ≠ 0) :
    (∑ i : ι, row i * star (row i)) ≠ 0 := by
  have hentry : ∃ i : ι, row i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hrow
    funext i
    exact hnone i
  have hpositive : 0 < ∑ i : ι, ‖row i‖ ^ 2 := by
    apply Finset.sum_pos' (by intro i _; positivity)
    obtain ⟨i, hi⟩ := hentry
    exact ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩
  have hsum :
      (∑ i : ι, row i * star (row i)) =
        ((∑ i : ι, ‖row i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Complex.ofReal_pow, Complex.star_def] using
      Complex.mul_conj' (row i)
  rw [hsum]
  exact Complex.ofReal_ne_zero.mpr hpositive.ne'

/-- Block-orthogonal rows are orthogonal for the Hermitian inner product. -/
theorem ComplexBlockOrthogonal.inner_zero
    {ι : Type*} [Fintype ι]
    (first second : ι → ℂ)
    (horth : ComplexBlockOrthogonal first second) :
    (∑ i : ι, first i * star (second i)) = 0 := by
  let levels : Finset ℝ := Finset.univ.image (fun i : ι => ‖first i‖)
  have hsum :
      (∑ level ∈ levels,
        ∑ i : ι, if ‖first i‖ = level then
          first i * star (second i) else 0) =
      ∑ i : ι, first i * star (second i) := by
    simp only [← Finset.sum_filter]
    exact Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := levels)
      (g := fun i : ι => ‖first i‖)
      (f := fun i : ι => first i * star (second i))
      (by intro i _; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [← hsum]
  apply Finset.sum_eq_zero
  intro level hlevel
  by_cases hpositive : 0 < level
  · exact horth level hpositive
  · have hzero : level = 0 := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hlevel
      exact le_antisymm (le_of_not_gt hpositive) (norm_nonneg _)
    subst level
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : first i = 0
    · simp [hi]
    · have hnorm : ‖first i‖ ≠ 0 := (norm_pos_iff.mpr hi).ne'
      simp [hnorm]

end SymPlGH
