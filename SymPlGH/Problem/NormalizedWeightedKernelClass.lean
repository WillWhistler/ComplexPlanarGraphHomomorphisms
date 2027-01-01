module

public import SymPlGH.Problem.WeightedHadamardKernel

/-!
# Normalisation of a complete weighted kernel class

A complete class of the column kernel has nonzero diagonal equal
to the sum of the weights. Dividing the class block by that sum
gives a complex Hadamard matrix with diagonal one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The class block read at unit diagonal. The original class
colour type and every entry of its weighted kernel are retained. -/
def normalizedWeightedKernelClass
    (W : Matrix I I ℂ) (v : I → ℂ) (C : Finset I) : Matrix C C ℂ :=
  fun x y => weightedHadamardKernel W v x.val y.val / ∑ i, v i

/-- Normalise a complete, closed, constant-modulus column class
of the weighted kernel. -/
theorem normalizedWeightedKernelClass_hadamard
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ)
    (unit : ∀ x, v x * star (v x) = 1)
    (c : ℝ) (flat : ∀ x y, weightedHadamardKernel W v x y ≠ 0 →
      ‖weightedHadamardKernel W v x y‖ = c)
    (C : Finset I) (nonempty : C.Nonempty)
    (closed : ∀ x y, x ∈ C → y ∉ C → weightedHadamardKernel W v x y = 0)
    (complete : ∀ x y, x ∈ C → y ∈ C → weightedHadamardKernel W v x y ≠ 0) :
    (∑ i, v i) ≠ 0 ∧ (normalizedWeightedKernelClass W v C).IsHadamard ∧
      ∀ x : C, normalizedWeightedKernelClass W v C x x = 1 := by
  let T := weightedHadamardKernel W v
  let s : ℂ := ∑ x, v x
  let R := normalizedWeightedKernelClass W v C
  obtain ⟨x₀, hx₀⟩ := nonempty
  have anchor : T x₀ x₀ ≠ 0 := complete x₀ x₀ hx₀ hx₀
  have Tdiag (x : I) : T x x = s := weightedHadamardKernel_diagonal W hadamard v x
  have sLive : s ≠ 0 := (Tdiag x₀) ▸ anchor
  have cNorm : ‖s‖ = c := (Tdiag x₀) ▸ flat x₀ x₀ anchor
  have normOne (x y : C) : ‖R x y‖ = 1 := by
    have h := flat x.val y.val (complete _ _ x.property y.property)
    change ‖T x.val y.val / s‖ = 1
    rw [norm_div, h, ← cNorm, div_self (norm_ne_zero_iff.mpr sLive)]
  have entryUnit (x y : C) : R x y ∈ unitary ℂ := by
    have h : R x y * star (R x y) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', normOne, Complex.ofReal_one, one_pow]
    exact Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans h, h⟩
  have gram (x y : C) (different : x ≠ y) : ∑ z : C, R x z * star (R y z) = 0 := by
    have base := congrFun
      (congrFun (weightedHadamardKernel_mul_conjTranspose W hadamard v unit) x.val) y.val
    have diff : x.val ≠ y.val := fun same => different (Subtype.ext same)
    have full : ∑ z : I, T x.val z * star (T y.val z) = 0 := by
      change (T * Tᴴ) x.val y.val = _ at base
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, ite_eq_right diff, mul_zero] using base
    have restricted : ∑ z : C, T x.val z.val * star (T y.val z.val) = 0 := by
      calc
        _ = ∑ z ∈ C, T x.val z * star (T y.val z) :=
          (Finset.sum_subtype C (fun _ => Iff.rfl) _).symm
        _ = ∑ z : I, T x.val z * star (T y.val z) := by
          apply Finset.sum_subset (Finset.subset_univ C)
          intro z _ outside
          rw [show T x.val z = 0 from closed x.val z x.property outside, zero_mul]
        _ = _ := full
    calc
      _ = (s⁻¹ * star s⁻¹) * ∑ z : C, T x.val z.val * star (T y.val z.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        change (T x.val z.val / s) * star (T y.val z.val / s) = _
        rw [div_eq_mul_inv, div_eq_mul_inv, star_mul]
        ring
      _ = _ := by rw [restricted, mul_zero]
  have Rgram : R * Rᴴ = (Fintype.card C : ℂ) • (1 : Matrix C C ℂ) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases eq : x = y
    · subst y
      simp only [Unitary.mul_star_self_of_mem (entryUnit x _), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ite_true, mul_one]
    · rw [gram x y eq, ite_eq_right eq, mul_zero]
  have Cpos : 0 < Fintype.card C := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have Cne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Cpos.ne'
  refine ⟨sLive, Matrix.IsHadamard.of_mul_conjTranspose entryUnit Rgram
    (IsRegular.of_ne_zero Cne), ?_⟩
  intro x
  change T x.val x.val / s = 1
  rw [Tdiag, div_self sLive]

end SymPlGH.TwoSorted
