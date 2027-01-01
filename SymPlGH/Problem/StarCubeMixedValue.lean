module

public import SymPlGH.Problem.StarCubeGram
public import SymPlGH.Problem.Odd.OddSpectrumMixedExpansion

/-!
# Mixed differences in the normalized star cube

The star support restricts all four unpinned faces to the sides of
the cube. In additive coordinates, the product on either third
face is the mixed difference of its unit phase, times a fixed scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators ComplexConjugate Classical

/-- Fixing two side colours confines the third colour to its side. -/
structure CubeStarSupport {V S₁ S₂ S₃ : Type*} (U : V → V → V → ℂ)
    (row₁ : S₁ ↪ V) (row₂ : S₂ ↪ V) (row₃ : S₃ ↪ V) : Prop where
  first : ∀ u b c, u ∉ Set.range row₁ → U u (row₂ b) (row₃ c) = 0
  second : ∀ a v c, v ∉ Set.range row₂ → U (row₁ a) v (row₃ c) = 0
  third : ∀ a b z, z ∉ Set.range row₃ → U (row₁ a) (row₂ b) z = 0

private theorem sum_of_vanishing_outside {V S M : Type*} [Fintype V] [Fintype S] [AddCommMonoid M]
    (row : S ↪ V) (f : V → M) (zero : ∀ v, v ∉ Set.range row → f v = 0) :
    (∑ v, f v) = ∑ s, f (row s) := by
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ absent
  exact zero v fun ⟨s, eq⟩ => absent (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, eq⟩)

/-- The Gram expression only uses the side colours of the cube when
its star has the three support restrictions. -/
theorem gram_eq_restricted {V S₁ S₂ S₃ : Type*} [Fintype V] [Fintype S₁] [Fintype S₂] [Fintype S₃]
    (U : V → V → V → ℂ) (row₁ : S₁ ↪ V) (row₂ : S₂ ↪ V) (row₃ : S₃ ↪ V)
    (support : CubeStarSupport U row₁ row₂ row₃) (a : S₁) (b : S₂) :
    gram U (row₁ a) (row₂ b) =
      ∑ u : S₁, ∑ v : S₂, ‖∑ c : S₃, slice U (row₁ a) (row₂ b) (row₁ u) (row₂ v) (row₃ c)‖ ^ 2 := by
  have third (u v : V) : (∑ z, slice U (row₁ a) (row₂ b) u v z) =
      ∑ c : S₃, slice U (row₁ a) (row₂ b) u v (row₃ c) := by
    apply sum_of_vanishing_outside row₃
    intro z missing
    simp only [slice, support.third a b z missing, zero_mul]
  have first (u v : V) (missing : u ∉ Set.range row₁) : (∑ z, slice U (row₁ a) (row₂ b) u v z) = 0 := by
    rw [third]
    apply Finset.sum_eq_zero
    intro c _
    simp only [slice, support.first u b c missing, map_zero, mul_zero, zero_mul]
  have second (u v : V) (missing : v ∉ Set.range row₂) : (∑ z, slice U (row₁ a) (row₂ b) u v z) = 0 := by
    rw [third]
    apply Finset.sum_eq_zero
    intro c _
    simp only [slice, support.second a v c missing, map_zero, mul_zero, zero_mul]
  unfold gram
  rw [sum_of_vanishing_outside row₁]
  · apply Finset.sum_congr rfl
    intro u _
    rw [sum_of_vanishing_outside row₂]
    · simp only [third]
    · intro v missing
      simp [second (row₁ u) v missing]
  · intro u missing
    simp [first u _ missing]

variable {A V : Type*} [AddCommGroup A] [Fintype A] [Fintype V]
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- The unscaled sum of squared mixed-difference amplitudes at a
pair of pinned side coordinates. -/
def mixedEnergy (side₁ side₂ side₃ : AddSubgroup A) (w : A → ℂ)
    (a : side₁) (b : side₂) : ℝ :=
  ∑ u : side₁, ∑ v : side₂, ‖∑ z : side₃,
    mixedDifference w (a.val - u.val) (2 • (v.val - b.val)) (2 • b.val - a.val - z.val)‖ ^ 2

/-- In cube coordinates the normalized star-cube binary is the
mixed energy divided by the fourth power of the side size. -/
theorem gram_eq_normalized_mixedEnergy (U : V → V → V → ℂ)
    (row₁ : side₁ ↪ V) (row₂ : side₂ ↪ V) (row₃ : side₃ ↪ V)
    (support : CubeStarSupport U row₁ row₂ row₃) (w : A → ℂ) (scale : ℝ)
    (scaleSq : scale ^ 2 = (Fintype.card side₃ : ℝ)⁻¹)
    (values : ∀ a b c, U (row₁ a) (row₂ b) (row₃ c) = (scale : ℂ) * w (2 • b.val - a.val - c.val))
    (a : side₁) (b : side₂) :
    gram U (row₁ a) (row₂ b) = ((Fintype.card side₃ : ℝ) ^ 4)⁻¹ * mixedEnergy side₁ side₂ side₃ w a b := by
  have expand (u : side₁) (v : side₂) (z : side₃) :
      slice U (row₁ a) (row₂ b) (row₁ u) (row₂ v) (row₃ z) =
        (scale : ℂ) ^ 4 * mixedDifference w (a.val - u.val) (2 • (v.val - b.val))
          (2 • b.val - a.val - z.val) := by
    let base := (2 : ℕ) • b.val - a.val - z.val
    have first : base + (a.val - u.val) = (2 : ℕ) • b.val - u.val - z.val := by unfold base; abel
    have second : base + (2 : ℕ) • (v.val - b.val) = (2 : ℕ) • v.val - a.val - z.val := by
      unfold base
      simp only [nsmul_sub]
      abel
    have both : base + (a.val - u.val) + (2 : ℕ) • (v.val - b.val) =
        (2 : ℕ) • v.val - u.val - z.val := by
      rw [first, nsmul_sub]
      abel
    simp only [slice, values, map_mul, Complex.conj_ofReal, mixedDifference]
    change _ = (scale : ℂ) ^ 4 *
      (w base * conj (w (base + (a.val - u.val))) * conj (w (base + 2 • (v.val - b.val))) *
        w (base + (a.val - u.val) + 2 • (v.val - b.val)))
    rw [both, first, second]
    ring
  have scaleNorm : ‖((scale : ℂ) ^ 4)‖ ^ 2 = ((Fintype.card side₃ : ℝ) ^ 4)⁻¹ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_right_comm |scale| 4 2, ← abs_pow, abs_of_nonneg (sq_nonneg scale),
      scaleSq, inv_pow]
  rw [gram_eq_restricted U row₁ row₂ row₃ support a b, mixedEnergy]
  simp only [expand, ← Finset.mul_sum, norm_mul, mul_pow, scaleNorm]

end SymPlGH.TwoSorted.StarCube
