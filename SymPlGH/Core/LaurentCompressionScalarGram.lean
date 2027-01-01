module

public import SymPlGH.Core.Finite.FiniteLaurentRowClearing
public import SymPlGH.Core.PolynomialScaledUnitary

/-!
# Projective constancy of a Laurent compression

One common clearing monomial works for the entire matrix and both
fixed compression maps. Scalar Gram on an infinite coordinate box
then determines the projective class at every torus point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Matrix

variable {τ : Type*} [Fintype τ] {m n r : ℕ}

/-- A fixed bilinear compression of a Laurent table is projectively
constant on the torus if its Gram is scalar on a coordinate box. -/
theorem finiteLaurentCompression_smul_of_scalarGram_box_core
    (phase : Fin m → Fin n → ℂ) (exponent : Fin m → Fin n → τ → ℤ)
    (L : Matrix (Fin r) (Fin m) ℂ) (R : Matrix (Fin n) (Fin r) ℂ) (a : Fin r)
    (real imag : τ → Set ℝ) (realInfinite : ∀ t, (real t).Infinite)
    (imagInfinite : ∀ t, (imag t).Infinite) (realNonzero : ∀ t, 0 ∉ real t)
    (gram : ∀ u v : τ → ℝ, (∀ t, u t ∈ real t) → (∀ t, v t ∈ imag t) →
      let z (t : τ) := (u t : ℂ) + Complex.I * (v t : ℂ)
      let U := L * Matrix.of (finiteLaurentRowTable phase exponent z) * R
      ∃ c : ℂ, U * Uᴴ = c • 1)
    (z₀ : τ → ℂ) (z₀Live : ∀ t, z₀ t ≠ 0)
    (invertible : IsUnit (L * Matrix.of (finiteLaurentRowTable phase exponent z₀) * R)) :
    ∀ z : τ → ℂ, (∀ t, z t ≠ 0) →
      ∃ c : ℂ, L * Matrix.of (finiteLaurentRowTable phase exponent z) * R =
        c • (L * Matrix.of (finiteLaurentRowTable phase exponent z₀) * R) := by
  let U (z : τ → ℂ) := L * Matrix.of (finiteLaurentRowTable phase exponent z) * R
  let P := L.map (C : ℂ →+* MvPolynomial τ ℂ) *
    Matrix.of (finiteLaurentClearedPolynomial phase exponent) * R.map (C : ℂ →+* MvPolynomial τ ℂ)
  let clear (z : τ → ℂ) := finiteLaurentClearingScalar exponent z
  have evalP (z : τ → ℂ) (live : ∀ t, z t ≠ 0) : P.map (eval z) = clear z • U z := by
    have evalL : (L.map (C : ℂ →+* MvPolynomial τ ℂ)).map (eval z) = L := by
      funext i j
      exact eval_C (L i j)
    have evalR : (R.map (C : ℂ →+* MvPolynomial τ ℂ)).map (eval z) = R := by
      funext i j
      exact eval_C (R i j)
    unfold P U
    rw [Matrix.map_mul, Matrix.map_mul, evalL, evalR,
      finiteLaurentClearedMatrix_eval _ _ _ live, Matrix.mul_smul, Matrix.smul_mul]
  have plainGram (u v : τ → ℝ) (hu : ∀ t, u t ∈ real t) (hv : ∀ t, v t ∈ imag t) :
      let z (t : τ) := (u t : ℂ) + Complex.I * (v t : ℂ)
      ∃ c : ℂ, (P.map (eval z)) * (P.map (eval z))ᴴ = c • 1 := by
    intro z
    have live (t : τ) : z t ≠ 0 := by
      intro zero
      have re : (z t).re = u t := by simp [z, Complex.mul_re]
      exact realNonzero t (by simpa only [← re, zero, Complex.zero_re] using hu t)
    obtain ⟨c, eq⟩ := gram u v hu hv
    change U z * (U z)ᴴ = c • 1 at eq
    refine ⟨clear z * star (clear z) * c, ?_⟩
    rw [evalP z live, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, eq, smul_smul, smul_smul]
  have scaledInvertible : IsUnit (P.map (eval z₀)) := by
    rw [evalP z₀ z₀Live]
    have scalarUnit : IsUnit (clear z₀) :=
      isUnit_iff_ne_zero.mpr (finiteLaurentClearingScalar_ne_zero exponent z₀ z₀Live)
    exact (isUnit_smul_iff scalarUnit.unit (U z₀)).2 invertible
  intro z live
  obtain ⟨b, proportional⟩ := polynomialMatrix_smul_of_scalarGram_box P a real imag
    realInfinite imagInfinite plainGram z₀ scaledInvertible z
  rw [evalP z live, evalP z₀ z₀Live, smul_smul] at proportional
  refine ⟨(clear z)⁻¹ * (b * clear z₀), ?_⟩
  change U z = _
  rw [← smul_smul, ← proportional, smul_smul, inv_mul_cancel₀
    (finiteLaurentClearingScalar_ne_zero exponent z live), one_smul]

end SymPlGH
