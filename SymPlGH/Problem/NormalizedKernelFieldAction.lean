module

public import SymPlGH.Problem.WeightedKernelFieldAction
public import SymPlGH.Problem.NormalizedWeightedKernelClass

/-!
# Galois covariance on normalized weighted kernel classes

The conjugating field action yields transposed conjugate ratios.
For a closed class, the positive matrix powers are the restrictions
of the full kernel powers with the normalization scale removed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- The action on a field ratio formed by dividing by the sum of the
weights. This formula reads the transposed normalized class kernel. -/
theorem normalizedWeightedKernelClass_conjugateAction
    (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (σ : K →+* K) (fixL : ∀ x y, σ (L x y) = L x y) (fixR : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (readConj : ∀ x, e (σ (a x)) = star (e (a x)))
    (C : Finset I) (i j : C) :
    e (σ (fieldWeightedHadamardKernel L R a i.val j.val / ∑ x, a x)) =
      star (normalizedWeightedKernelClass W (fun x => e (a x)) C j i) := by
  have read := fieldWeightedHadamardKernel_embed_action L R e W left right σ fixL fixR a
    (fun x => star (e (a x))) readConj i.val j.val
  rw [← weightedHadamardKernel_conjTranspose, Matrix.conjTranspose_apply] at read
  rw [map_div₀, map_div₀, read, map_sum, map_sum]
  simp only [readConj, normalizedWeightedKernelClass, star_div₀, star_sum]

omit [Field K] in
private theorem submatrix_pow_of_closed_rows
    (T : Matrix I I ℂ) (C : Finset I)
    (closed : ∀ x y, x ∈ C → y ∉ C → T x y = 0) (m : ℕ) :
    (T.submatrix (fun i : C => i.val) (fun i : C => i.val)) ^ m =
      (T ^ m).submatrix (fun i : C => i.val) (fun i : C => i.val) := by
  induction m with
  | zero =>
    ext i j
    simp only [pow_zero, Matrix.submatrix_apply, Matrix.one_apply, Subtype.val_inj]
  | succ m h =>
    rw [pow_succ' _ m, h, pow_succ' _ m]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    calc
      _ = ∑ z ∈ C, T x.val z * (T ^ m) z y.val :=
        (Finset.sum_subtype C (fun _ => Iff.rfl) _).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ C)
        intro i _ missing
        rw [closed _ _ x.property missing, zero_mul]

/-- The positive power action on a single closed normalized block.
The exponent is m + 1 and the Hadamard order contributes exponent
m, with the weight sum contributing exponent m + 1. -/
theorem normalizedWeightedKernelClass_pow_succ_of_fieldAction
    (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (hadamard : W.IsHadamard)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (σ : K →+* K) (fixL : ∀ x y, σ (L x y) = L x y) (fixR : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (m : ℕ) (readPower : ∀ x, e (σ (a x)) = (e (a x)) ^ (m + 1))
    (C : Finset I)
    (closed : ∀ x y, x ∈ C → y ∉ C → weightedHadamardKernel W (fun z => e (a z)) x y = 0)
    (i j : C) :
    (normalizedWeightedKernelClass W (fun x => e (a x)) C ^ (m + 1)) i j =
      ((Fintype.card I : ℂ) ^ m / (∑ x, e (a x)) ^ (m + 1)) *
        e (σ (fieldWeightedHadamardKernel L R a i.val j.val)) := by
  let T := weightedHadamardKernel W (fun x => e (a x))
  let s : ℂ := ∑ x, e (a x)
  have eq : normalizedWeightedKernelClass W (fun x => e (a x)) C =
      s⁻¹ • T.submatrix (fun i : C => i.val) (fun i : C => i.val) := by
    ext x y
    change T x.val y.val / s = s⁻¹ * T x.val y.val
    rw [div_eq_mul_inv, mul_comm]
  rw [eq, smul_pow, submatrix_pow_of_closed_rows T C closed]
  change (s⁻¹ : ℂ) ^ (m + 1) * (T ^ (m + 1)) i.val j.val = _
  rw [show (T ^ (m + 1)) i.val j.val = _ from
    weightedHadamardKernel_pow_succ_of_fieldAction L R e W hadamard left right
      σ fixL fixR a m readPower i.val j.val, inv_pow, div_eq_mul_inv]
  dsimp only [s]
  ac_rfl

end SymPlGH.TwoSorted
