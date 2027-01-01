module

public import SymPlGH.Problem.Native.NativeMarkedFourCycle
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionClassRowGram

/-!
# The native marked Fourier reader and its Gram

Complementary bundles and conjugate mark words give the squared
modulus of a marked path. Reversing the bundle sizes at the two
ends gives its adjoint in the same native palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  (embed : P.field.K →+* ℂ)
  (a b c d : ℕ) (first second : List (Fin P.rightFields.length))
  (firstGrade : ((first.map R.right_grade).sum) ≡ a+b [MOD R.rightOrder])
  (secondGrade : ((second.map R.right_grade).sum) ≡ c+d [MOD R.rightOrder])
  (startNeutral : R.leftOrder ∣ a+c) (endNeutral : R.leftOrder ∣ b+d)

/-- A marked path between the two original left colours. -/
def markedPathRead : Matrix (Fin l) (Fin l) ℂ :=
  fun x y => ∑ j : Fin r, embed (P.block x j) ^ a *
    embed (gradedProductTable P.rightFields first j) * embed (P.block y j) ^ b

/-- A complementary bundle reads the conjugate of the original power. -/
theorem power_eq_star_power_of_complement {z : ℂ} {a c period : ℕ}
    (positive : 0 < period) (full : z ^ period = 1) (sum : a+c = period) : z ^ c = star (z ^ a) := by
  have live : z ≠ 0 := by
    intro zero
    rw [zero, zero_pow positive.ne'] at full
    exact zero_ne_one full
  have norm : ‖z ^ a‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one full positive.ne', one_pow]
  apply mul_left_cancel₀ (pow_ne_zero a live)
  rw [← pow_add, sum, full, unitPhase_mul_star _ norm]

/-- The reader is the exact square of the path modulus when all
four bundles and the two private words are conjugate in pairs. -/
theorem nativeMarkedFourCycle_map_eq_squaredModulus
    (period : ℕ) (positive : 0 < period)
    (firstSum : a+c = period) (secondSum : b+d = period)
    (roots : ∀ i j, embed (P.block i j) ^ period = 1)
    (paired : ∀ j, embed (gradedProductTable P.rightFields second j) =
      star (embed (gradedProductTable P.rightFields first j))) :
    let T := markedPathRead embed a b first
    (nativeMarkedFourCycle R a b c d first second firstGrade secondGrade startNeutral endNeutral).table.map embed =
      fun x y => T x y * star (T x y) := by
  intro T
  ext x y
  simp only [Matrix.map_apply, nativeMarkedFourCycle_table, map_mul, map_sum, map_pow, T, markedPathRead,
    star_sum, star_mul, paired,
    power_eq_star_power_of_complement positive (roots x _) firstSum,
    power_eq_star_power_of_complement positive (roots y _) secondSum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end SymPlGH.TwoSorted
