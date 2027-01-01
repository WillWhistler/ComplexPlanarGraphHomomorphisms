module

public import SymPlGH.Core.XZZConcreteSpectrum
public import SymPlGH.Core.XZZDegreeThreeInterpolation
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Prime.Int

/-!
# Conjugation of the concrete XZZ quadratic spectrum

The two irrational device eigenvalues are the images of the two
conjugate roots in `ℚ[√32793]`. This module transfers an equality of
their integer powers from the chosen real embedding through the
quadratic field, applies its star involution, and maps back.
-/

@[expose] public section

namespace SymPlGH.XZZ

private theorem notSquare32793_nat :
    ¬ IsSquare (32793 : ℕ) := by
  rintro ⟨m, hm⟩
  have hsplit : m ≤ 181 ∨ 182 ≤ m := by omega
  rcases hsplit with h | h <;> nlinarith

theorem notSquare32793_rat :
    ¬ IsSquare (32793 : ℚ) := by
  intro h
  exact notSquare32793_nat (Rat.isSquare_natCast_iff.mp h)

instance : Fact (¬ IsSquare (32793 : ℚ)) :=
  ⟨notSquare32793_rat⟩

/-- The quadratic number field containing the XZZ eigenvalues. -/
abbrev XZZQuadratic := QuadraticAlgebra ℚ 32793 0

noncomputable instance : Field XZZQuadratic := inferInstance

/-- Evaluate the formal quadratic root at the positive real square
root. -/
noncomputable def xzzQuadraticToReal : XZZQuadratic →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift
    ⟨Real.sqrt (32793 : ℝ), by
      simp [Algebra.smul_def]⟩

/-- The real embedding of the quadratic field is injective. -/
theorem xzzQuadraticToReal_injective :
    Function.Injective xzzQuadraticToReal := by
  have hirr : Irrational (Real.sqrt (32793 : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr notSquare32793_nat
  apply (QuadraticAlgebra.lift_injective_iff
    (by simp [Algebra.smul_def])).mpr
  apply (LinearIndependent.pair_iff' (one_ne_zero : (1 : ℝ) ≠ 0)).mpr
  intro q hq
  apply hirr
  refine ⟨q, ?_⟩
  simpa using hq

/-- Formal preimages of the three XZZ eigenvalues in the quadratic
number field. -/
def xzzQuadraticAlpha : XZZQuadratic := ⟨26, 0⟩

/-- The element of the XZZ quadratic field with coordinates `(209/2, 1/2)`. -/
def xzzQuadraticBeta : XZZQuadratic := ⟨209 / 2, 1 / 2⟩

/-- The element with coordinates `(209/2, -1/2)`, the conjugate of `xzzQuadraticBeta`. -/
def xzzQuadraticGamma : XZZQuadratic := ⟨209 / 2, -(1 / 2)⟩

/-- The real embedding sends `α` to `α`. -/
theorem xzzQuadraticToReal_alpha :
    xzzQuadraticToReal xzzQuadraticAlpha = xzzAlpha := by
  simp [xzzQuadraticToReal, xzzQuadraticAlpha,
    QuadraticAlgebra.lift_apply_apply, xzzAlpha,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- The real embedding sends `β` to `β`. -/
theorem xzzQuadraticToReal_beta :
    xzzQuadraticToReal xzzQuadraticBeta = xzzBeta := by
  simp [xzzQuadraticToReal, xzzQuadraticBeta,
    QuadraticAlgebra.lift_apply_apply, xzzBeta,
    Algebra.smul_def]
  ring

/-- The real embedding sends `γ` to `γ`. -/
theorem xzzQuadraticToReal_gamma :
    xzzQuadraticToReal xzzQuadraticGamma = xzzGamma := by
  simp [xzzQuadraticToReal, xzzQuadraticGamma,
    QuadraticAlgebra.lift_apply_apply, xzzGamma,
    Algebra.smul_def]
  ring

/-- Conjugation fixes `α`. -/
theorem xzzQuadratic_star_alpha :
    star xzzQuadraticAlpha = xzzQuadraticAlpha := by
  ext <;> norm_num [xzzQuadraticAlpha,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

/-- Conjugation sends `β` to `γ`. -/
theorem xzzQuadratic_star_beta :
    star xzzQuadraticBeta = xzzQuadraticGamma := by
  ext <;> norm_num [xzzQuadraticBeta, xzzQuadraticGamma,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

/-- Conjugation sends `γ` to `β`. -/
theorem xzzQuadratic_star_gamma :
    star xzzQuadraticGamma = xzzQuadraticBeta := by
  ext <;> norm_num [xzzQuadraticBeta, xzzQuadraticGamma,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

/-- Any relation among the concrete real eigenvalues remains true
after swapping the two quadratic conjugates. -/
theorem xzzSpectrum_relation_swap
    (l m k : ℤ)
    (h : xzzAlpha ^ l * xzzBeta ^ m * xzzGamma ^ k = 1) :
    xzzAlpha ^ l * xzzBeta ^ k * xzzGamma ^ m = 1 := by
  have hquad :
      xzzQuadraticAlpha ^ l * xzzQuadraticBeta ^ m *
        xzzQuadraticGamma ^ k = 1 := by
    apply xzzQuadraticToReal_injective
    simpa [xzzQuadraticToReal_alpha,
      xzzQuadraticToReal_beta,
      xzzQuadraticToReal_gamma] using h
  have hstar := congrArg
    (star : XZZQuadratic → XZZQuadratic) hquad
  have hquadSwap :
      xzzQuadraticAlpha ^ l * xzzQuadraticBeta ^ k *
        xzzQuadraticGamma ^ m = 1 := by
    simpa [star_mul, star_zpow₀,
      xzzQuadratic_star_alpha, xzzQuadratic_star_beta,
      xzzQuadratic_star_gamma,
      mul_comm, mul_left_comm, mul_assoc] using hstar
  have hrealSwap := congrArg xzzQuadraticToReal hquadSwap
  simpa [xzzQuadraticToReal_alpha,
    xzzQuadraticToReal_beta,
    xzzQuadraticToReal_gamma] using hrealSwap

/-- The exact nonrelation premise for the concrete XZZ spectrum,
including all integer exponent differences. -/
theorem xzzSpectrum_no_homogeneous_relation :
    ∀ l m k : ℤ,
      l + m + k = 0 →
      xzzAlpha ^ l * xzzBeta ^ m * xzzGamma ^ k = 1 →
      l = 0 ∧ m = 0 ∧ k = 0 :=
  xzzSpectrum_no_homogeneous_relation_of_swap
    xzzSpectrum_relation_swap

end SymPlGH.XZZ
