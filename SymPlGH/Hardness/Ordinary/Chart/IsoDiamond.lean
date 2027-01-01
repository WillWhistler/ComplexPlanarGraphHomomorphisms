module

public import SymPlGH.Hardness.Ordinary.Chart.Isotropic
public import SymPlGH.Hardness.Ordinary.Chart.CubeMetric
public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Problem.HadamardUniformDualSaturation

/-!
# The diamond of the isotropic family

Lemma 35.4, the properties of `Δ(R(z))` used before the
Kronecker form: each sum of the entries of `A_k(z)` is `n (1 + z)^e`, so
`P_i(z)` has the diagonal `(1 + z)^e / n` and the row sums one; the twin
relation of `Δ(R(z))` is `D(F) = H'`; at `z = 0`, `R(0) = P_H` and
`Δ(P_H) = q 1_{F'}`, and at `z = 1`, `R(1) = m P_F` and `Δ(P_F) = q 1_{H'}`.

* `diamond_row_eq_of_dual`: the diamond of a matrix supported on a relation
  `X` has equal rows on the classes of `D(X)`;
* `isoKernel_rowSum`, `isoKernel_trace`: the row sums `(1 + z)^e` and the
  trace `q / h` of `R(z)`;
* `isoKernel_zero`, `isoKernel_one`: `R(0)` is the class average of the
  twins and `R(1)` is `2^e` times the class average of the support;
* `realOppositeDiamond_smul`, `diamond_isoKernel_poly`: the diamond is linear
  and its entries at `R(z)` are polynomials in `z`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary SymPlGH.TwoSorted SymPlGH.Core Polynomial
open scoped BigOperators Matrix
open Classical

variable {ι : Type} [Fintype ι]

/-- **Rows of a diamond on the dual classes**: if `S` vanishes off the
relation `X`, the diamond of `S` has equal rows on each class of `D(X)`. -/
theorem diamond_row_eq_of_dual [DecidableEq ι] (H : Matrix ι ι ℂ) (hadamard : H.IsHadamard) (X : Setoid ι)
    (S : Matrix ι ι ℝ) (supp : ∀ a b, S a b ≠ 0 → X.r a b) {i j : ι}
    (hij : (hadamardColumnDual H hadamard X).r i j) :
    realOppositeDiamond H S i = realOppositeDiamond H S j := by
  funext l
  unfold realOppositeDiamond
  congr 1
  rw [oppositeDiamond_apply, oppositeDiamond_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hS : S a b = 0
  · simp [hS]
  have hab := hij a b (supp a b hS)
  -- `H a j = p H a i`, `H b j = p H b i` with `|p| = 1`
  have ua : star (H a i) * H a i = 1 := by
    rw [← Unitary.star_mul_self_of_mem (hadamard.apply_mem a i)]
  have ub : star (H b i) * H b i = 1 := by
    rw [← Unitary.star_mul_self_of_mem (hadamard.apply_mem b i)]
  set p := diamondColumnPhase H j i a with hp
  have hpa : H a j = p * H a i := by
    simp only [hp, diamondColumnPhase]
    linear_combination (-(H a j)) * ua
  have hpb : H b j = p * H b i := by
    rw [hab]
    simp only [diamondColumnPhase]
    linear_combination (-(H b j)) * ub
  have hpu : star p * p = 1 := by
    have u1 : star (H a j) * H a j = 1 := by
      rw [← Unitary.star_mul_self_of_mem (hadamard.apply_mem a j)]
    have : star (p * H a i) * (p * H a i) = 1 := by rw [← hpa]; exact u1
    rw [star_mul] at this
    linear_combination this - (star p * p) * ua
  have key : H a j * star (H b j) = H a i * star (H b i) := by
    rw [hpa, hpb, star_mul]
    linear_combination (H a i * star (H b i)) * hpu
  rw [key]

/-- The diamond is linear in the inserted matrix. -/
theorem realOppositeDiamond_smul (H : Matrix ι ι ℂ) (c : ℝ) (S : Matrix ι ι ℝ) :
    realOppositeDiamond H (c • S) = c • realOppositeDiamond H S := by
  ext j l
  simp only [realOppositeDiamond, Matrix.smul_apply, smul_eq_mul, oppositeDiamond_apply]
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; ring

/-- The diamond entries are linear in the entries of the inserted matrix. -/
theorem realOppositeDiamond_eq_sum (H : Matrix ι ι ℂ) (S : Matrix ι ι ℝ) (j l : ι) :
    realOppositeDiamond H S j l = ∑ a, ∑ b, S a b *
      (H a j * star (H b j) * star (H a l * star (H b l))).re := by
  simp only [realOppositeDiamond, oppositeDiamond_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]

namespace CubeChart

variable {e : ℕ} (K : CubeChart ι e)

/-- Every row sum of the isotropic kernel at `z` is `(1 + z) ^ e`. -/
theorem isoKernel_rowSum (z : ℝ) (u : ι) : ∑ v, K.isoKernel z u v = (1 + z) ^ e := by
  have hh : (K.h : ℝ) ≠ 0 := by exact_mod_cast K.h_pos.ne'
  have := K.sum_class u (fun x => (K.h : ℝ)⁻¹ * ∏ l, (if K.φ u l = x l then 1 else z))
  simp only [isoKernel]
  have hs := sum_isingEntry (fun _ => z) (K.φ u)
  unfold isingEntry at hs
  rw [this, ← Finset.mul_sum, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

/-- The trace of the isotropic kernel is the number of colours divided by `h`. -/
theorem isoKernel_trace (z : ℝ) : Matrix.trace (K.isoKernel z) = Fintype.card ι * (K.h : ℝ)⁻¹ := by
  simp only [Matrix.trace, Matrix.diag, isoKernel, K.F.refl, ↓reduceIte, Finset.prod_const_one,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The polynomial entries of `R(z)`. -/
def isoPoly (u v : ι) : ℝ[X] :=
  if K.F u v then C ((K.h : ℝ)⁻¹) * ∏ l, (if K.φ u l = K.φ v l then 1 else X) else 0

/-- Each entry of the isotropic kernel is the evaluation of a polynomial. -/
theorem isoKernel_eq_eval (z : ℝ) (u v : ι) : K.isoKernel z u v = (K.isoPoly u v).eval z := by
  simp only [isoKernel, isoPoly]
  split_ifs
  · rw [eval_mul, eval_C, eval_prod]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.prod_congr rfl fun l _ => by split_ifs <;> simp
  · simp

/-- `R(0)` is the class average of the twins. -/
theorem isoKernel_zero (E : Setoid ι) (hE : ∀ u v, E.r u v ↔ K.F u v ∧ K.φ u = K.φ v)
    (wE : ClassAverageWidth E K.h) : K.isoKernel 0 = matrixClassAverage E := by
  ext u v
  simp only [isoKernel, matrixClassAverage, wE u]
  by_cases huv : E.r u v
  · obtain ⟨hF, hφ⟩ := (hE u v).mp huv
    simp [huv, hF, hφ]
  · simp only [huv, ↓reduceIte]
    by_cases hF : K.F u v
    · have hφ : K.φ u ≠ K.φ v := fun h => huv ((hE u v).mpr ⟨hF, h⟩)
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hφ
      simp only [hF, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), mul_zero]
    · simp [hF]

/-- `R(1)` is `2^e` times the class average of the support. -/
theorem isoKernel_one (wF : ClassAverageWidth K.F (K.h * 2 ^ e)) :
    K.isoKernel 1 = ((2 : ℝ) ^ e) • matrixClassAverage K.F := by
  ext u v
  have hh : (K.h : ℝ) ≠ 0 := by exact_mod_cast K.h_pos.ne'
  simp only [isoKernel, matrixClassAverage, wF u, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [ite_self, Finset.prod_const_one, mul_one]
    push_cast
    field_simp
  · simp

end CubeChart

/-- **The diamond entries at `R(z)` are polynomials in `z`.** -/
theorem diamond_isoKernel_poly {e : ℕ} (K : CubeChart ι e) (H : Matrix ι ι ℂ) (j l : ι) :
    ∃ P : ℝ[X], ∀ z, realOppositeDiamond H (K.isoKernel z) j l = P.eval z := by
  refine ⟨∑ a, ∑ b, C ((H a j * star (H b j) * star (H a l * star (H b l))).re) *
    K.isoPoly a b, fun z => ?_⟩
  rw [realOppositeDiamond_eq_sum]
  simp only [eval_finsetSum, eval_mul, eval_C, ← K.isoKernel_eq_eval]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end SymPlGH.Hardness.Ordinary.Chart
