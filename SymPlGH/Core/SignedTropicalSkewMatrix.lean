module

public import SymPlGH.Core.LogSeriesTropicalProduct
public import SymPlGH.Problem.CliffordWordActions
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Max-plus products on a full sign cube

The middle sign pattern can be chosen independently in every
coordinate. For a skew coefficient matrix, the maximum of the
two-step expression is the sum of the absolute values of one
signed column difference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Classical BigOperators

variable {X J : Type} [Fintype X] [Nonempty X] [Fintype J]

open SymPlGH.SheetSelector (bitSign)

private theorem sup_signedDot
    (bits : X → J → Bool) (covers : Function.Surjective bits)
    (u : J → ℝ) (factor : ℝ) (nonnegative : 0 ≤ factor) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun x : X => factor * ((bitSign ∘ bits x) ⬝ᵥ u)) =
      factor * ∑ j, |u j| := by
  have component (x : X) (j : J) : bitSign (bits x j) * u j ≤ |u j| := by
    cases bits x j <;> simp [bitSign, le_abs_self, neg_le_abs]
  apply le_antisymm
  · apply Finset.sup'_le
    intro x _
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => component x j)) nonnegative
  · let signs (j : J) : Bool := decide (u j < 0)
    obtain ⟨x,read⟩ := covers signs
    have value : ((bitSign ∘ bits x) ⬝ᵥ u) = ∑ j, |u j| := by
      rw [read]
      apply Finset.sum_congr rfl
      intro j _
      by_cases negative : u j < 0
      · simp [Function.comp_apply, signs, bitSign, negative, abs_of_neg negative]
      · simp [Function.comp_apply, signs, bitSign, negative, abs_of_nonneg (le_of_not_gt negative)]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ x) (by rw [value])

/-- Max-plus contraction of a skew form on a full sign cube
reads the exact `ℓ¹` norm after the chosen coordinate projection. -/
theorem tropicalSeries_apply_of_signCubeSkew
    (bits : X → J → Bool) (covers : Function.Surjective bits)
    (α : Matrix J J ℝ) (skew : αᵀ = -α)
    (scale : ℝ) (nonnegative : 0 ≤ scale)
    (A : Matrix X X ℝ)
    (read : ∀ x y, A x y = scale * ((bitSign ∘ bits x) ⬝ᵥ α *ᵥ (bitSign ∘ bits y)))
    (x y : X) :
    tropicalSeries A A x y =
      scale * ∑ j, |(α *ᵥ ((bitSign ∘ bits y) - (bitSign ∘ bits x))) j| := by
  let sign (p : X) : J → ℝ := bitSign ∘ bits p
  let u := α *ᵥ (sign y - sign x)
  have exact (z : X) : A x z + A z y = scale * (sign z ⬝ᵥ u) := by
    rw [read, read]
    change scale * (sign x ⬝ᵥ α *ᵥ sign z) + scale * (sign z ⬝ᵥ α *ᵥ sign y) =
      scale * (sign z ⬝ᵥ α *ᵥ (sign y - sign x))
    rw [← Matrix.dotProduct_transpose_mulVec α (sign z) (sign x), skew, Matrix.neg_mulVec,
      Matrix.mulVec_sub, dotProduct_sub, dotProduct_neg]
    ring
  simp only [tropicalSeries, Matrix.of_apply, exact]
  exact sup_signedDot bits covers u scale nonnegative

end SymPlGH
