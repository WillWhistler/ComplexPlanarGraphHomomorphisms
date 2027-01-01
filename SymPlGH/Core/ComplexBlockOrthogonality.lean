module

public import Mathlib

/-!
# Block orthogonality at one nonzero modulus level

Cai–Chen's block-orthogonality condition partitions a row by the
distinct positive moduli of its entries. When every nonzero entry of
one row has the same modulus, the condition is exactly ordinary
Hermitian orthogonality. This finite-vector lemma isolates that step.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators
open scoped Classical

/-- The modulus-level sums in the block-orthogonality condition.
The second row need not have the same support; a separate block-rank
condition handles that in the function-level criterion. -/
def ComplexBlockOrthogonal {ι : Type*} [Fintype ι]
    (first second : ι → ℂ) : Prop :=
  ∀ level : ℝ, 0 < level →
    (∑ i : ι,
      if ‖first i‖ = level
      then first i * star (second i)
      else 0) = 0

/-- One nonzero modulus level makes ordinary orthogonality imply all
block-orthogonality equations. -/
theorem complexBlockOrthogonal_of_uniformNorm_of_inner_zero
    {ι : Type*} [Fintype ι]
    (first second : ι → ℂ) (radius : ℝ)
    (huniform : ∀ i, first i ≠ 0 →
      ‖first i‖ = radius)
    (hinner : (∑ i : ι,
      first i * star (second i)) = 0) :
    ComplexBlockOrthogonal first second := by
  intro level hlevel
  by_cases hsame : level = radius
  · subst level
    have hterm (i : ι) :
        (if ‖first i‖ = radius
          then first i * star (second i)
          else 0) =
        first i * star (second i) := by
      by_cases hzero : first i = 0
      · simp [hzero]
      · simp [huniform i hzero]
    calc
      (∑ i : ι,
          if ‖first i‖ = radius
          then first i * star (second i)
          else 0) =
        ∑ i : ι, first i * star (second i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hterm i
      _ = 0 := hinner
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hzero : first i = 0
    · simp [hzero]
    · have hradius := huniform i hzero
      have hne : radius ≠ level := Ne.symm hsame
      simp [hradius, hne]

end SymPlGH
