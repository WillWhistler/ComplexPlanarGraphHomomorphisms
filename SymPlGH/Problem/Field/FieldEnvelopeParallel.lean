module

public import SymPlGH.Problem.Field.FieldClassInclusion
public import SymPlGH.Problem.Field.FieldReaderRangeIsometry

/-!
# The rows of the field range against the field classes

Section 14 (field currents, the shore `A_L`: if T(x, z) != 0, then rho_(xz)(y) = t_y omega_C(x, z) for y
in C). When every reader row
factors at a pin `p` as `U(p) ρ_p(y)`, the conjugate of the row of the field range at `p` is a multiple of the
compression `G^* ρ_p` of `ρ_p` by the field-class inclusion: on the support of `U` the class phases transport
`ρ_p` within each class, and off it the row vanishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped BigOperators Matrix Classical

variable {C I K : Type*} [Fintype C] [Fintype I] [Field K]
  {conj : K →+* K} {V : C → I → K} {mass : ℕ}
  (D : FieldReaderClassChart conj V mass) (embed : K →+* ℂ)

/-- **The conjugate row of the field range is parallel to the compressed probe vector** (Section 14):
if `embed (V y p) = U p · ρ_p(y)` for every reader colour `y`, there is a scalar `c` with
`conj(fieldRangeInclusion(p, C)) = c · (G^* ρ_p)(C)` for every class `C`, `G` the field-class inclusion. -/
theorem fieldRange_conj_parallel [Fintype (FieldReaderClass V)] (compatible : ∀ t, embed (conj t) = star (embed t))
    (ρ : I → C → ℂ) (U : I → ℂ) (factor : ∀ y p, embed (V y p) = U p * ρ p y) (p : I) :
    ∃ c : ℂ, ∀ a : FieldReaderClass V,
      star (fieldRangeInclusion embed V mass p a) = c * ((fieldClassInclusion D embed)ᴴ *ᵥ ρ p) a := by
  set w : ℂ := (Real.sqrt (D.width : ℝ) : ℂ)
  set m : ℂ := (Real.sqrt (mass : ℝ) : ℂ)
  have wreal : star w = w := by simp [w]
  have mreal : star m = m := by simp [m]
  have wpos : w ≠ 0 := by
    simp only [w, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.width_pos)).ne'
  have unit : ∀ y, star (embed (fieldReaderPhase conj V mass y)) * embed (fieldReaderPhase conj V mass y) = 1 := by
    intro y
    have e := congrArg embed (D.unit y)
    rw [map_mul, compatible, map_one] at e
    rw [mul_comm]; exact e
  have star_range : ∀ a, star (fieldRangeInclusion embed V mass p a) =
      m⁻¹ * embed (V (fieldReaderRepresentative V a) p) := by
    intro a
    simp only [fieldRangeInclusion, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_star,
      star_inv₀]
    rw [mreal]
  by_cases hU : U p = 0
  · refine ⟨0, fun a => ?_⟩
    rw [star_range, factor, hU]
    simp
  · refine ⟨U p / (m * w), fun a => ?_⟩
    have transport : ∀ y, fieldReaderClass V y = a →
        ρ p y = embed (fieldReaderPhase conj V mass y) * ρ p (fieldReaderRepresentative V a) := by
      intro y hy
      have e := congrArg embed (D.row y p)
      rw [map_mul, factor, factor, hy] at e
      apply mul_left_cancel₀ hU
      rw [e]; ring
    have compress : ((fieldClassInclusion D embed)ᴴ *ᵥ ρ p) a =
        ∑ y : C, if fieldReaderClass V y = a then w⁻¹ * ρ p (fieldReaderRepresentative V a) else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, fieldClassInclusion, classDecoder]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : fieldReaderClass V y = a
      · simp only [hy, ite_true, star_mul', star_inv₀]
        rw [transport y hy, show star (↑√↑D.width : ℂ) = w from wreal, ← mul_assoc,
          mul_assoc w⁻¹ (star _), unit, mul_one]
      · simp [hy]
    have count : (Finset.univ.filter fun y => fieldReaderClass V y = a).card = D.width := by
      have := D.size (fieldReaderRepresentative V a)
      simp only [fieldReaderClassSize, fieldReaderClass_representative] at this
      exact this
    rw [compress, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, count, nsmul_eq_mul,
      star_range, factor]
    have ww : (D.width : ℂ) = w * w := by
      simp only [w]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp
    rw [ww]
    have mpos : m ≠ 0 ∨ m = 0 := (em (m = 0)).symm.imp id id
    rcases mpos with hm | hm
    · field_simp
    · rw [hm]; simp
end SymPlGH.Envelope
