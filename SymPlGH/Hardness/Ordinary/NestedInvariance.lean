module

public import SymPlGH.Hardness.Ordinary.Channel.NestedBlocks

/-!
# The disc values on the outer code

Section 32 (the crossed nonnegative tests on the outer
code). The disc values `N_b = |A_b|^{∘2}` (`Channel.nestedNorm`) and the
profile Gram (`Channel.nestedProfile`) depend on the colours only through
their classes in `E = D(X)` (`nestedNorm_dual_left`, `nestedNorm_dual_right`,
`nestedProfile_dual_left`, `nestedProfile_dual_right`): on an `X`-class the
columns `z` and `z'` of `H` with `z ~E z'` differ by a unit factor, so the
frame vectors do (`frameVec_dual`) and `A_b` changes by a unit factor in each
argument. The rank-one equation is therefore read on the outer code
(`localRankOne_of_classes`). The disc values are a Gram matrix
(`nestedEntry_eq_gram`), so a nonzero entry has nonzero diagonal at its ends
(`nestedNorm_diag_ne_zero`), and `N_b` is symmetric (`nestedNorm_symm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Crossed

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.TwoSorted
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vectors `v_z` cut to the class of `y₀`. -/
def cutVec (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ z : ι) : ι → ℂ :=
  fun y => if X.r y₀ y then nestedVec H T z y else 0

omit [DecidableEq ι] in
/-- **The disc values are a Gram matrix.** -/
theorem nestedEntry_eq_gram (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ z z' : ι) :
    nestedEntry H X T y₀ z z' = gramOf (cutVec H X T y₀) z z' := by
  simp only [nestedEntry, gramOf, cutVec, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The disc values are symmetric in their last two arguments. -/
theorem nestedNorm_symm (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ z z' : ι) :
    nestedNorm H X T y₀ z z' = nestedNorm H X T y₀ z' z := by
  simp only [nestedNorm, nestedEntry_eq_gram, gramOf_swap _ z z', Complex.star_def,
    Complex.normSq_conj]

omit [DecidableEq ι] in
/-- If a disc value is nonzero, so is the diagonal disc value at its first argument. -/
theorem nestedNorm_diag_ne_zero (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ)
    {y₀ z z' : ι} (h : nestedNorm H X T y₀ z z' ≠ 0) : nestedNorm H X T y₀ z z ≠ 0 := by
  intro h0
  apply h
  simp only [nestedNorm, nestedEntry_eq_gram, map_eq_zero] at h0 ⊢
  exact gramOf_eq_zero_left _ h0 z'

omit [Fintype ι] [DecidableEq ι] in
/-- The rank-one equation read on classes. -/
theorem localRankOne_of_classes {κ : Type} (N : Matrix ι ι ℝ) (cls : ι → κ) (M : Matrix κ κ ℝ)
    (hN : ∀ i j, N i j = M (cls i) (cls j)) (symm : ∀ k l, M k l = M l k)
    (rank : ∀ k l, M k l ≠ 0 → M k l * M l k = M k k * M l l) : LocalRankOne N := by
  intro i j h
  rw [hN] at h ⊢
  rw [hN, hN, sq, ← rank _ _ h, symm (cls j) (cls i)]

section Dual

variable {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
variable {X : Setoid ι}
include hH hsym

omit hsym in
/-- Every entry of `H` has unit modulus. -/
theorem normSq_entry (i j : ι) : Complex.normSq (H i j) = 1 := by
  have h := unit_mul_star hH i j
  rw [Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

/-- **Dual columns on a class**: for `z ~E z'` the frame vectors differ by the
unit `conj H(y₀, z) H(y₀, z')`. -/
theorem frameVec_dual (y₀ : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    frameVec H X y₀ z' = (star (H y₀ z) * H y₀ z') • frameVec H X y₀ z := by
  funext y
  simp only [frameVec, Pi.smul_apply, smul_eq_mul]
  by_cases hy : X.r y₀ y
  · simp only [hy, ite_true]
    have e1 : H y z' = ratio H y₀ y z' * H y₀ z' := entry_eq_ratio hH y₀ y z'
    rw [← ratio_eq_of_dual hH hsym hy hz] at e1
    rw [e1]
    simp only [ratio]
    ring
  · simp [hy]

omit hsym in
/-- The product of the conjugate of one entry and another has unit modulus. -/
theorem normSq_unit (y₀ z z' : ι) :
    Complex.normSq ((starRingEnd ℂ) (H y₀ z) * H y₀ z') = 1 := by
  rw [map_mul, Complex.normSq_conj, normSq_entry hH, normSq_entry hH, one_mul]

omit hsym in
/-- The product of the conjugate of one entry and another has unit modulus, in the form `conj w · w
    = 1`. -/
theorem star_unit_mul (y₀ z z' : ι) :
    star (star (H y₀ z) * H y₀ z') * (star (H y₀ z) * H y₀ z') = 1 := by
  simp only [Complex.star_def]
  rw [← Complex.normSq_eq_conj_mul_self, normSq_unit hH, Complex.ofReal_one]

variable (incl : X ≤ hadamardColumnDual H hH X)
variable {T : Matrix ι ι ℝ} (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
include incl hT off

/-- Moving the first free argument within its dual class multiplies the nested entry by a
    unimodular phase. -/
theorem nestedEntry_dual_left (y₀ w : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    nestedEntry H X T y₀ z' w = star (star (H y₀ z) * H y₀ z') * nestedEntry H X T y₀ z w := by
  rw [nestedEntry_eq hH hsym incl hT off, nestedEntry_eq hH hsym incl hT off, gramOf, gramOf,
    frameVec_dual hH hsym y₀ hz, Matrix.mulVec_smul, star_smul, smul_dotProduct, smul_eq_mul]

/-- Moving the second free argument within its dual class multiplies the nested entry by a
    unimodular phase. -/
theorem nestedEntry_dual_right (y₀ w : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    nestedEntry H X T y₀ w z' = (star (H y₀ z) * H y₀ z') * nestedEntry H X T y₀ w z := by
  rw [nestedEntry_eq hH hsym incl hT off, nestedEntry_eq hH hsym incl hT off, gramOf, gramOf,
    frameVec_dual hH hsym y₀ hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]


/-- The disc values are constant on classes of the column dual in their first free argument. -/
theorem nestedNorm_dual_left (y₀ w : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    nestedNorm H X T y₀ z' w = nestedNorm H X T y₀ z w := by
  simp only [nestedNorm]
  rw [nestedEntry_dual_left hH hsym incl hT off y₀ w hz, Complex.normSq_mul]
  simp only [Complex.star_def, Complex.normSq_conj]
  rw [normSq_unit hH, one_mul]

/-- The disc values are constant on classes of the column dual in their second free argument. -/
theorem nestedNorm_dual_right (y₀ w : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    nestedNorm H X T y₀ w z' = nestedNorm H X T y₀ w z := by
  simp only [nestedNorm]
  rw [nestedEntry_dual_right hH hsym incl hT off y₀ w hz, Complex.normSq_mul]
  simp only [Complex.star_def]
  rw [normSq_unit hH, one_mul]

/-- The real part of a diagonal nested entry is constant on dual classes. -/
theorem nestedEntry_self_dual (y₀ : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    (nestedEntry H X T y₀ z' z').re = (nestedEntry H X T y₀ z z).re := by
  rw [nestedEntry_dual_left hH hsym incl hT off y₀ z' hz,
    nestedEntry_dual_right hH hsym incl hT off y₀ z hz, ← mul_assoc, star_unit_mul hH, one_mul]

/-- The nested profile is constant on classes of the column dual in its first argument. -/
theorem nestedProfile_dual_left (w : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    nestedProfile H X T z' w = nestedProfile H X T z w := by
  simp only [nestedProfile]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [nestedEntry_self_dual hH hsym incl hT off y₀ hz]

/-- The nested profile is constant on classes of the column dual in its second argument. -/
theorem nestedProfile_dual_right (w : ι) {z z' : ι} (hz : (hadamardColumnDual H hH X).r z z') :
    nestedProfile H X T w z' = nestedProfile H X T w z := by
  simp only [nestedProfile]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [nestedEntry_self_dual hH hsym incl hT off y₀ hz]

end Dual

end SymPlGH.Hardness.Ordinary.Crossed
