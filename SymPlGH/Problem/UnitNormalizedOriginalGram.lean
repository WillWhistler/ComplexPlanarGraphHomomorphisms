module

public import SymPlGH.Core.ComplexNormalizedGram
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Normalized row Gram of a rectangular block

Scaling each nonzero row to unit norm gives a Hermitian Gram with
unit diagonal, the original rank and the original proportionality
relation. The modulus-square table detects those classes at one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix ComplexOrder

variable {X Y : Type*} [Fintype Y]

/-- The real squared norm of one row. -/
def rowSquaredNorm (A : Matrix X Y ℂ) (x : X) : ℝ :=
  ∑ a : Y, ‖A x a‖ ^ 2

/-- The positive inverse row norm, with zero kept at a zero row. -/
def inverseRowNorm (A : Matrix X Y ℂ) (x : X) : ℝ :=
  (Real.sqrt (rowSquaredNorm A x))⁻¹

/-- Scale each row by its own inverse norm. -/
def unitNormalizedRows (A : Matrix X Y ℂ) : Matrix X Y ℂ :=
  fun x a => (inverseRowNorm A x : ℂ) * A x a

/-- The normalized Hermitian row Gram, over the original row type. -/
def unitNormalizedRowGram (A : Matrix X Y ℂ) : Matrix X X ℂ :=
  unitNormalizedRows A * (unitNormalizedRows A)ᴴ

/-- Squared row norms are nonnegative. -/
theorem rowSquaredNorm_nonnegative (A : Matrix X Y ℂ) (x : X) :
    0 ≤ rowSquaredNorm A x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared norm of a nonzero row is positive. -/
theorem rowSquaredNorm_positive (A : Matrix X Y ℂ) (x : X)
    (live : ∃ a : Y, A x a ≠ 0) : 0 < rowSquaredNorm A x := by
  obtain ⟨a, ha⟩ := live
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, sq_pos_of_pos
    (norm_pos_iff.mpr ha)⟩

/-- Inverse row norms are positive. -/
theorem inverseRowNorm_positive (A : Matrix X Y ℂ) (x : X)
    (live : ∃ a : Y, A x a ≠ 0) : 0 < inverseRowNorm A x :=
  inv_pos.mpr (Real.sqrt_pos.2 (rowSquaredNorm_positive A x live))

/-- Normalized rows have unit norm. -/
theorem unitNormalizedRows_sqNorm (A : Matrix X Y ℂ) (x : X)
    (live : ∃ a : Y, A x a ≠ 0) : rowSquaredNorm (unitNormalizedRows A) x = 1 := by
  have positive := rowSquaredNorm_positive A x live
  have scale (a : Y) :
      ‖unitNormalizedRows A x a‖ ^ 2 = inverseRowNorm A x ^ 2 * ‖A x a‖ ^ 2 := by
    change ‖(inverseRowNorm A x : ℂ) * A x a‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inverseRowNorm_positive A x live), mul_pow]
  calc
    rowSquaredNorm (unitNormalizedRows A) x = ∑ a : Y,
        inverseRowNorm A x ^ 2 * ‖A x a‖ ^ 2 := Finset.sum_congr rfl (fun a _ => scale a)
    _ = inverseRowNorm A x ^ 2 * rowSquaredNorm A x :=
      (Finset.mul_sum Finset.univ (fun a : Y => ‖A x a‖ ^ 2) (inverseRowNorm A x ^ 2)).symm
    _ = 1 := by
      rw [inverseRowNorm, inv_pow, Real.sq_sqrt positive.le, inv_mul_cancel₀ positive.ne']

/-- Normalized rows are nonzero. -/
theorem unitNormalizedRows_nonzero (A : Matrix X Y ℂ) (x : X)
    (live : ∃ a : Y, A x a ≠ 0) : ∃ a : Y, unitNormalizedRows A x a ≠ 0 := by
  obtain ⟨a, h⟩ := live
  exact ⟨a, mul_ne_zero (Complex.ofReal_ne_zero.mpr (inverseRowNorm_positive A x ⟨a, h⟩).ne') h⟩

/-- Two nonzero rows are proportional exactly when their unit normalizations are. -/
theorem unitNormalizedRows_proportional_iff (A : Matrix X Y ℂ) (x y : X)
    (hx : ∃ a : Y, A x a ≠ 0) (hy : ∃ a : Y, A y a ≠ 0) :
    FlatRowsProportional (unitNormalizedRows A) x y ↔ FlatRowsProportional A x y := by
  let r : ℂ := inverseRowNorm A x
  let s : ℂ := inverseRowNorm A y
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inverseRowNorm_positive A x hx).ne'
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (inverseRowNorm_positive A y hy).ne'
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨r⁻¹ * (c * s), mul_ne_zero (inv_ne_zero hr) (mul_ne_zero hc hs), fun a => ?_⟩
    have step : r * A x a = c * (s * A y a) := h a
    calc
      _ = r⁻¹ * (r * A x a) := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      _ = _ := by rw [step]; ring
  · rintro ⟨c, hc, h⟩
    refine ⟨r * (c * s⁻¹), mul_ne_zero hr (mul_ne_zero hc (inv_ne_zero hs)), fun a => ?_⟩
    change r * A x a = (r * (c * s⁻¹)) * (s * A y a)
    rw [h]
    calc
      _ = (r * c) * (s⁻¹ * s) * A y a := by rw [inv_mul_cancel₀ hs, mul_one, mul_assoc]
      _ = _ := by ring

/-- The unit-normalized row Gram matrix is Hermitian. -/
theorem unitNormalizedRowGram_hermitian (A : Matrix X Y ℂ) :
    (unitNormalizedRowGram A).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (unitNormalizedRows A)

/-- The unit normalized row Gram matrix has 1 on the diagonal at nonzero rows. -/
theorem unitNormalizedRowGram_diagonal (A : Matrix X Y ℂ) (x : X)
    (live : ∃ a : Y, A x a ≠ 0) : unitNormalizedRowGram A x x = 1 := by
  let C := unitNormalizedRows A
  change (∑ a : Y, C x a * star (C x a)) = 1
  have formula : (∑ a : Y, C x a * star (C x a)) = (rowSquaredNorm C x : ℂ) := by
    rw [rowSquaredNorm, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' (C x a)
  rw [formula, unitNormalizedRows_sqNorm A x live, Complex.ofReal_one]

/-- Squared modulus of the normalized Gram is the finite complex
normalized Gram ratio of the unit rows. -/
theorem unitNormalizedRowGram_norm_sq_eq (A : Matrix X Y ℂ) (x y : X)
    (hx : ∃ a : Y, A x a ≠ 0) (hy : ∃ a : Y, A y a ≠ 0) :
    ‖unitNormalizedRowGram A x y‖ ^ 2 =
      SymPlGH.finiteComplexNormalizedGram (unitNormalizedRows A) x y := by
  have ratio := SymPlGH.finiteComplexNormalizedGram_formula
    (fun i a => unitNormalizedRows A i a) x y
  change SymPlGH.finiteComplexNormalizedGram (unitNormalizedRows A) x y =
    ‖unitNormalizedRowGram A x y‖ ^ 2 /
      (rowSquaredNorm (unitNormalizedRows A) x * rowSquaredNorm (unitNormalizedRows A) y) at ratio
  rw [unitNormalizedRows_sqNorm A x hx, unitNormalizedRows_sqNorm A y hy, mul_one, div_one] at ratio
  exact ratio.symm

/-- Entries of the unit normalized row Gram matrix at nonzero rows have squared modulus at most 1. -/
theorem unitNormalizedRowGram_norm_sq_le_one (A : Matrix X Y ℂ) (x y : X)
    (hx : ∃ a : Y, A x a ≠ 0) (hy : ∃ a : Y, A y a ≠ 0) :
    ‖unitNormalizedRowGram A x y‖ ^ 2 ≤ 1 := by
  rw [unitNormalizedRowGram_norm_sq_eq A x y hx hy]
  exact SymPlGH.finiteComplexNormalizedGram_le_one _ _ _

/-- Maximal Gram modulus is exactly proportionality in the original
block, including its original row phases. -/
theorem unitNormalizedRowGram_norm_eq_one_iff (A : Matrix X Y ℂ) (x y : X)
    (hx : ∃ a : Y, A x a ≠ 0) (hy : ∃ a : Y, A y a ≠ 0) :
    ‖unitNormalizedRowGram A x y‖ = 1 ↔ FlatRowsProportional A x y := by
  have sq_symm : ‖unitNormalizedRowGram A x y‖ ^ 2 =
      ‖unitNormalizedRowGram A y x‖ ^ 2 := by
    rw [unitNormalizedRowGram_norm_sq_eq A x y hx hy,
      unitNormalizedRowGram_norm_sq_eq A y x hy hx]
    exact SymPlGH.finiteComplexNormalizedGram_symm _ _ _
  have sq : (‖unitNormalizedRowGram A x y‖ = 1) ↔
      (‖unitNormalizedRowGram A x y‖ ^ 2 = 1) := by
    constructor
    · intro h
      rw [h, one_pow]
    · intro h
      exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp
        (by simpa only [pow_two, mul_one] using h)
  rw [sq, sq_symm, unitNormalizedRowGram_norm_sq_eq A y x hy hx]
  exact (SymPlGH.finiteComplexNormalizedGram_eq_one_iff _ y x
    (unitNormalizedRows_nonzero A y hy) (unitNormalizedRows_nonzero A x hx)).trans
      (unitNormalizedRows_proportional_iff A x y hx hy)

variable [Fintype X]

/-- The normalized Gram has the rank of the original rectangular
matrix because the row scalings are invertible. -/
theorem unitNormalizedRowGram_rank (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ a : Y, A x a ≠ 0) : (unitNormalizedRowGram A).rank = A.rank := by
  classical
  let scale (x : X) : ℂ := inverseRowNorm A x
  have diagonal : unitNormalizedRows A = Matrix.diagonal scale * A := by
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  have determinant : (Matrix.diagonal scale).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Complex.ofReal_ne_zero.mpr (inverseRowNorm_positive A i (live i)).ne')
  rw [unitNormalizedRowGram, Matrix.rank_self_mul_conjTranspose, diagonal]
  exact Matrix.rank_mul_eq_right_of_det_ne_zero _ _ determinant

end SymPlGH.TwoSorted
