module

public import SymPlGH.Paper.Section32NestedPrintedWheatstone
public import SymPlGH.Hardness.Ordinary.OddUnary
public import SymPlGH.Hardness.Ordinary.NestedInvariance
public import SymPlGH.Hardness.Ordinary.ClassDiamond

/-!
# The sum of the disc values (Lemma 32.7)

For the proof of Lemma 32.7: the sum `ds` of the disc values of `T` over the parts of `X`
(`discSum`, summed over all base indices, which counts each part `|X|` times).

* `gramNormSq_quad_nonneg`: the entrywise squared modulus of a Gram matrix is positive
  semidefinite as a real matrix (Schur).
* `discSum_posSemidef`, `discSum_symm`, `discSum_nonneg`, `discSum_dual_left`, `_right`: `ds` is
  symmetric, positive semidefinite, nonnegative and constant on the parts of `ann(X)`.
* `nestedNorm_rankOne_of_dominated`: if `ds` satisfies the rank-one equation at a pair of indices,
  so does each disc value at which the entry is nonzero.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.NestedPrinted

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Crossed SymPlGH.TwoSorted
open scoped BigOperators Matrix ComplexConjugate Classical

section Gram

variable {ι β : Type} [Fintype ι] [Fintype β]

/-- Reordering four sums. -/
theorem sum_comm_pairs {α γ : Type} [Fintype α] [Fintype γ] {M : Type} [AddCommMonoid M]
    (f : α → α → γ → γ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Schur for the squared modulus of a Gram matrix**: the real quadratic form of
`|⟨x_z, x_z'⟩|²` is a sum of squared moduli. -/
theorem gramNormSq_quad_eq (x : ι → β → ℂ) (w : ι → ℝ) :
    w ⬝ᵥ ((fun z z' => Complex.normSq (gramOf x z z')) *ᵥ w) =
      ∑ y, ∑ y', Complex.normSq (∑ z, (w z : ℂ) * (x z y * star (x z y'))) := by
  apply Complex.ofReal_injective
  simp only [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, gramOf, Pi.star_apply, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_pairs]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  simp only [Complex.star_def, Complex.conj_conj]
  ring

theorem gramNormSq_quad_nonneg (x : ι → β → ℂ) (w : ι → ℝ) :
    0 ≤ w ⬝ᵥ ((fun z z' => Complex.normSq (gramOf x z z')) *ᵥ w) := by
  rw [gramNormSq_quad_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end Gram

section Disc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of the disc values over all base indices. -/
def discSum (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun z z' => ∑ y₀, nestedNorm H X T y₀ z z'

omit [DecidableEq ι] in
theorem nestedNorm_quad_nonneg (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (y₀ : ι)
    (w : ι → ℝ) : 0 ≤ w ⬝ᵥ (nestedNorm H X T y₀ *ᵥ w) := by
  have e : nestedNorm H X T y₀ = fun z z' => Complex.normSq (gramOf (cutVec H X T y₀) z z') := by
    funext z z'
    simp only [nestedNorm, nestedEntry_eq_gram]
  rw [e]
  exact gramNormSq_quad_nonneg _ w

omit [DecidableEq ι] in
theorem discSum_quad (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (discSum H X T *ᵥ w) = ∑ y₀, w ⬝ᵥ (nestedNorm H X T y₀ *ᵥ w) := by
  simp only [discSum, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem discSum_symm (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (z z' : ι) :
    discSum H X T z z' = discSum H X T z' z := by
  simp only [discSum, nestedNorm_symm]

omit [DecidableEq ι] in
theorem discSum_nonneg (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) (z z' : ι) :
    0 ≤ discSum H X T z z' :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq ι] in
theorem discSum_isSymm (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) :
    (discSum H X T).IsSymm := by
  ext z z'
  rw [transpose_apply, discSum_symm]

omit [DecidableEq ι] in
theorem discSum_posSemidef (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) :
    (discSum H X T).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext z z'
    rw [conjTranspose_apply, star_trivial, discSum_symm]
  · rw [star_trivial, discSum_quad]
    exact Finset.sum_nonneg fun y₀ _ => nestedNorm_quad_nonneg H X T y₀ w

/-- The quadratic form of a matrix on two indices. -/
theorem quad_two (M : Matrix ι ι ℝ) (symm : ∀ u v, M u v = M v u) (z z' : ι)
    (s t : ℝ) :
    (fun y => (if y = z then s else 0) + (if y = z' then t else 0)) ⬝ᵥ
        (M *ᵥ fun y => (if y = z then s else 0) + (if y = z' then t else 0)) =
      s ^ 2 * M z z + 2 * s * t * M z z' + t ^ 2 * M z' z' := by
  simp only [dotProduct, mulVec, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [symm z' z]
  ring

/-- **The 2 × 2 domination step.** If `B ≤ A` as quadratic forms on two indices, `B` is
positive semidefinite there with `B(z, z) ≠ 0`, and `A` satisfies the rank-one equation, then so
does `B`. -/
theorem rankOne_of_dominated {A11 A12 A22 B11 B12 B22 : ℝ}
    (QB : ∀ s t : ℝ, 0 ≤ s ^ 2 * B11 + 2 * s * t * B12 + t ^ 2 * B22)
    (QAB : ∀ s t : ℝ, s ^ 2 * B11 + 2 * s * t * B12 + t ^ 2 * B22 ≤
      s ^ 2 * A11 + 2 * s * t * A12 + t ^ 2 * A22)
    (hA : A12 ^ 2 = A11 * A22) (hB11 : B11 ≠ 0) : B12 ^ 2 = B11 * B22 := by
  have b11 : 0 < B11 := lt_of_le_of_ne (by simpa using QB 1 0) (Ne.symm hB11)
  have a11 : 0 < A11 := lt_of_lt_of_le b11 (by simpa using QAB 1 0)
  have det : 0 ≤ B11 * B22 - B12 ^ 2 := by
    have h := QB (-B12) B11
    have : B11 * (B11 * B22 - B12 ^ 2) ≥ 0 := by nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) b11
  have qa : A12 ^ 2 * A11 + 2 * A12 * (-A11) * A12 + (-A11) ^ 2 * A22 = 0 := by
    have : A12 ^ 2 * A11 + 2 * A12 * (-A11) * A12 + (-A11) ^ 2 * A22 = A11 * (A11 * A22 - A12 ^ 2) := by
      ring
    rw [this, hA]; ring
  have qb0 := QB A12 (-A11)
  have qb1 := QAB A12 (-A11)
  have qb : A12 ^ 2 * B11 + 2 * A12 * (-A11) * B12 + (-A11) ^ 2 * B22 = 0 := by linarith
  have id : B11 * (A12 ^ 2 * B11 + 2 * A12 * (-A11) * B12 + (-A11) ^ 2 * B22) =
      (B11 * A12 - B12 * A11) ^ 2 + (B11 * B22 - B12 ^ 2) * A11 ^ 2 := by ring
  rw [qb, mul_zero] at id
  have h1 : (B11 * B22 - B12 ^ 2) * A11 ^ 2 = 0 := by nlinarith [sq_nonneg (B11 * A12 - B12 * A11)]
  have h2 : B11 * B22 - B12 ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h) a11.ne'
  linarith

omit [DecidableEq ι] in
/-- **From the sum of the disc values to each disc value.** -/
theorem nestedNorm_rankOne_of_discSum (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ)
    (y₀ : ι) {z z' : ι} (hds : discSum H X T z z' ^ 2 = discSum H X T z z * discSum H X T z' z')
    (hne : nestedNorm H X T y₀ z z' ≠ 0) :
    nestedNorm H X T y₀ z z' ^ 2 = nestedNorm H X T y₀ z z * nestedNorm H X T y₀ z' z' := by
  classical
  by_cases hzz : z = z'
  · subst hzz; ring
  have symN : ∀ y u v, nestedNorm H X T y u v = nestedNorm H X T y v u := fun y u v =>
    nestedNorm_symm H X T y u v
  have QN : ∀ y (s t : ℝ), 0 ≤ s ^ 2 * nestedNorm H X T y z z + 2 * s * t * nestedNorm H X T y z z' +
      t ^ 2 * nestedNorm H X T y z' z' := fun y s t => by
    rw [← quad_two _ (symN y) z z']
    exact nestedNorm_quad_nonneg H X T y _
  refine rankOne_of_dominated (QN y₀) (fun s t => ?_) hds (nestedNorm_diag_ne_zero H X T hne)
  have e : s ^ 2 * discSum H X T z z + 2 * s * t * discSum H X T z z' + t ^ 2 * discSum H X T z' z' =
      ∑ y, (s ^ 2 * nestedNorm H X T y z z + 2 * s * t * nestedNorm H X T y z z' +
        t ^ 2 * nestedNorm H X T y z' z') := by
    simp only [discSum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [e]
  exact Finset.single_le_sum (f := fun y => s ^ 2 * nestedNorm H X T y z z +
    2 * s * t * nestedNorm H X T y z z' + t ^ 2 * nestedNorm H X T y z' z')
    (fun y _ => QN y s t) (Finset.mem_univ y₀)

end Disc

end SymPlGH.Paper.NestedPrinted
