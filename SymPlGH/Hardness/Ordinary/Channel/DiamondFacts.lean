module

public import SymPlGH.Problem.OppositeDiamond
public import SymPlGH.Hardness.Ordinary.Channel.NestedScalar

/-!
# The alternating diamond on positive and positive definite matrices

Lemma 33.5: for a
complex Hadamard `H` and the real diamond `Δ = realOppositeDiamond H`,

* `realOppositeDiamond_quad_nonneg`, `realOppositeDiamond_symm`: `Δ(S)` is
  symmetric positive semidefinite for every entrywise nonnegative `S`;
* `realOppositeDiamond_ones`: `Δ(J) = q² I` (orthogonal columns);
* `realOppositeDiamond_posDef_of_pos`: an entrywise positive `S` has a
  positive definite diamond;
* `realOppositeDiamond_pos_of_posDef`: a positive definite `R` has an
  entrywise positive diamond.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted
open scoped BigOperators Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- Positive definiteness of a real matrix on real vectors. -/
def RealPosDef (M : Matrix ι ι ℝ) : Prop := ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)

/-- A real positive definite matrix has trivial kernel. -/
theorem eq_zero_of_mulVec_eq_zero {M : Matrix ι ι ℝ} (hM : RealPosDef M) {v : ι → ℝ}
    (h : M *ᵥ v = 0) : v = 0 := by
  by_contra hv
  have := hM v hv
  rw [h, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- The real opposite diamond is additive. -/
theorem realOppositeDiamond_add (H : Matrix ι ι ℂ) (S S' : Matrix ι ι ℝ) :
    realOppositeDiamond H (S + S') = realOppositeDiamond H S + realOppositeDiamond H S' := by
  ext j l
  simp only [realOppositeDiamond, oppositeDiamond_apply, Matrix.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, Complex.add_re]

/-- The real opposite diamond is homogeneous in its matrix argument. -/
theorem realOppositeDiamond_smul (H : Matrix ι ι ℂ) (c : ℝ) (S : Matrix ι ι ℝ) :
    realOppositeDiamond H (c • S) = c • realOppositeDiamond H S := by
  ext j l
  simp only [realOppositeDiamond, oppositeDiamond_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (c : ℂ) * (S a b : ℂ) * (H a j * star (H b j)) * star (H a l * star (H b l)) =
    (c : ℂ) * ((S a b : ℂ) * (H a j * star (H b j)) * star (H a l * star (H b l))) by ring,
    Complex.re_ofReal_mul]

/-- The real quadratic form of the diamond of a nonnegative matrix is nonnegative. -/
theorem realOppositeDiamond_quad_nonneg (H : Matrix ι ι ℂ) {S : Matrix ι ι ℝ}
    (nn : ∀ a b, 0 ≤ S a b) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (realOppositeDiamond H S *ᵥ x) := by
  have h := (oppositeDiamond_posSemidef H S nn).dotProduct_mulVec_nonneg (fun j => (x j : ℂ))
  have e : ((x ⬝ᵥ (realOppositeDiamond H S *ᵥ x) : ℝ) : ℂ) =
      ((star (fun j => (x j : ℂ)) ⬝ᵥ (oppositeDiamond H S *ᵥ fun j => (x j : ℂ))).re : ℂ) := by
    congr 1
    simp only [dotProduct, Matrix.mulVec, realOppositeDiamond, Complex.re_sum, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show (x j : ℂ) * (oppositeDiamond H S j l * (x l : ℂ)) =
      ((x j * x l : ℝ) : ℂ) * oppositeDiamond H S j l by push_cast; ring, Complex.re_ofReal_mul]
    ring
  have := (Complex.le_def.mp h).1
  simp only [Complex.zero_re] at this
  exact_mod_cast (Complex.ofReal_injective e) ▸ this

/-- The real opposite diamond of a nonnegative matrix is symmetric. -/
theorem realOppositeDiamond_symm (H : Matrix ι ι ℂ) {S : Matrix ι ι ℝ}
    (nn : ∀ a b, 0 ≤ S a b) (j l : ι) :
    realOppositeDiamond H S j l = realOppositeDiamond H S l j := by
  have h := (oppositeDiamond_posSemidef H S nn).isHermitian.apply j l
  simp only [realOppositeDiamond]
  rw [← h, Complex.star_def, Complex.conj_re]

/-- **`Δ(J) = q² I`** by orthogonality of the columns of `H`. -/
theorem realOppositeDiamond_ones (hH : H.IsHadamard) (j l : ι) :
    realOppositeDiamond H (Matrix.of fun _ _ => (1 : ℝ)) j l =
      if j = l then (Fintype.card ι : ℝ) ^ 2 else 0 := by
  have e : oppositeDiamond H (Matrix.of fun _ _ => (1 : ℝ)) j l =
      (∑ a, star (H a l) * H a j) * star (∑ a, star (H a l) * H a j) := by
    simp only [oppositeDiamond_apply]
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.of_apply, Complex.ofReal_one, one_mul, star_mul', star_star]
    ring
  have col' : ∑ a, star (H a l) * H a j = if j = l then (Fintype.card ι : ℂ) else 0 := by
    have := congrFun (congrFun hH.conjTranspose_mul l) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [this]
    by_cases h : j = l
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [realOppositeDiamond, e, col']
  by_cases h : j = l
  · simp [h, sq]
  · simp [h]

/-- **An entrywise positive matrix has a positive definite diamond.** -/
theorem realOppositeDiamond_posDef_of_pos (hH : H.IsHadamard) {S : Matrix ι ι ℝ}
    (pos : ∀ a b, 0 < S a b) : RealPosDef (realOppositeDiamond H S) := by
  intro x hx
  have hne : (Finset.univ : Finset (ι × ι)).Nonempty := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hx
    exact ⟨(i, i), Finset.mem_univ _⟩
  set c := (Finset.univ : Finset (ι × ι)).inf' hne (fun p => S p.1 p.2)
  have cpos : 0 < c := by
    rw [Finset.lt_inf'_iff]; exact fun p _ => pos p.1 p.2
  have cle : ∀ a b, c ≤ S a b := fun a b => Finset.inf'_le _ (Finset.mem_univ (a, b))
  have split : S = (S - c • Matrix.of fun _ _ => (1 : ℝ)) + c • Matrix.of fun _ _ => (1 : ℝ) := by abel
  rw [split, realOppositeDiamond_add, realOppositeDiamond_smul, Matrix.add_mulVec,
    dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have first := realOppositeDiamond_quad_nonneg H (S := S - c • Matrix.of fun _ _ => (1 : ℝ))
    (fun a b => by simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, sub_nonneg]; exact cle a b) x
  have ones : x ⬝ᵥ (realOppositeDiamond H (Matrix.of fun _ _ => (1 : ℝ)) *ᵥ x) =
      (Fintype.card ι : ℝ) ^ 2 * (x ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, realOppositeDiamond_ones hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  have xx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    calc 0 < x i * x i := mul_self_pos.mpr hi
      _ ≤ ∑ j, x j * x j :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)
  have q0 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by
    have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
    positivity
  rw [ones]
  nlinarith [mul_pos cpos (mul_pos q0 xx)]

/-- A real positive definite matrix is injective on complex vectors. -/
theorem complex_eq_zero_of_realPosDef {R : Matrix ι ι ℝ} (hR : RealPosDef R) {z : ι → ℂ}
    (h : (R.map Complex.ofRealHom) *ᵥ z = 0) : z = 0 := by
  have re : R *ᵥ (fun j => (z j).re) = 0 := funext fun i => by
    have := congrArg Complex.re (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using this
  have im : R *ᵥ (fun j => (z j).im) = 0 := funext fun i => by
    have := congrArg Complex.im (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using this
  have r0 := eq_zero_of_mulVec_eq_zero hR re
  have i0 := eq_zero_of_mulVec_eq_zero hR im
  funext j
  exact Complex.ext (congrFun r0 j) (congrFun i0 j)

/-- A symmetric real positive definite matrix is positive semidefinite. -/
theorem posSemidef_of_realPosDef {R : Matrix ι ι ℝ} (hs : R.IsSymm) (hR : RealPosDef R) :
    R.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  · by_cases hx : x = 0
    · simp [hx]
    · simpa using (hR x hx).le

/-- **A positive definite matrix has an entrywise positive diamond.** -/
theorem realOppositeDiamond_pos_of_posDef (hH : H.IsHadamard) {R : Matrix ι ι ℝ}
    (hs : R.IsSymm) (hR : RealPosDef R) (j l : ι) : 0 < realOppositeDiamond H R j l := by
  have psd := posSemidef_of_realPosDef hs hR
  refine (realOppositeDiamond_nonnegative H R psd j l).lt_of_ne fun h0 => ?_
  have ker := (realOppositeDiamond_eq_zero_iff_mulVec H R psd j l).mp h0.symm
  have z0 := complex_eq_zero_of_realPosDef hR ker
  obtain ⟨a⟩ : Nonempty ι := ⟨j⟩
  have := congrFun z0 a
  simp only [Pi.zero_apply] at this
  have u1 := Unitary.star_mul_self_of_mem (hH.apply_mem a j)
  have u2 := Unitary.star_mul_self_of_mem (hH.apply_mem a l)
  have : star (H a j) * H a l * (H a j * star (H a l)) = 1 := by
    calc star (H a j) * H a l * (H a j * star (H a l))
        = (star (H a j) * H a j) * (star (H a l) * H a l) := by ring
      _ = 1 := by rw [u1, u2, one_mul]
  rw [‹star (H a j) * H a l = 0›, zero_mul] at this
  exact zero_ne_one this

end SymPlGH.Hardness.Ordinary.Channel
