module

public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.PoweredSourceCubeRangeOverlap
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Merging right ratio slides along a word

Sections 13 and 14: a reading of a carrier that
slides through its passage of `A_R` along the right ratio rectangle of a source pair `(A, B)`, and a
reading of a second carrier that slides along the rectangle of `(B, C)`, multiply to a reading of the
successive carrier that slides along the rectangle of `(A, C)`. The intermediate source cancels by the
row orthogonality of `B`. Iterated along a word based at one source, the product reading of the word
slides along the rectangle of that source with itself, the crossing of the two strands.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The block of the right ratio rectangle of the source pair `(A, B)` from the input colour `y` to the
output colour `v`: `n⁻¹ |σ><σ|` with `σ(i) = A_(iy) conj(B_(iv))`. -/
def rightRatioBlock (A B : Matrix I I ℂ) (v y : I) : Matrix I I ℂ :=
  (Fintype.card I : ℂ)⁻¹ • vecMulVec (poweredRightRatio A B y v) (star (poweredRightRatio A B y v))

/-- The product reading of two readings at the same colour. -/
def productReading (Λ : Matrix I X ℂ) (M : Matrix I Y ℂ) : Matrix I (X × Y) ℂ :=
  Matrix.of fun x p => Λ x p.1 * M x p.2

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **The intermediate source cancels** (Section 14, mirrored): summed over the intermediate colour,
the entries of the rectangles of `(A, B)` and `(B, C)` at the same reading colour `f` vanish unless the
two read colours agree, and then give the rectangle of `(A, C)`. -/
theorem rightRatioBlock_merge (A B C : Matrix I I ℂ) (bHadamard : B.IsHadamard) (v y f x z : I) :
    ∑ k, rightRatioBlock A B k y f x * rightRatioBlock B C v k f z =
      if x = z then rightRatioBlock A C v y f x else 0 := by
  set n := (Fintype.card I : ℂ) with hn
  have row : ∀ k, star (B f k) * B f k = 1 := fun k => Unitary.star_mul_self_of_mem (bHadamard.apply_mem f k)
  have orth : (∑ k, B x k * star (B z k)) = if x = z then n else 0 := by
    have h := congrArg (fun M : Matrix I I ℂ => M x z) bHadamard.mul_conjTranspose
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero] using h
  have term (k : I) : rightRatioBlock A B k y f x * rightRatioBlock B C v k f z =
      (n⁻¹ * n⁻¹ * (A f y * star (A x y) * star (C f v) * C z v)) * (B x k * star (B z k)) := by
    simp only [rightRatioBlock, Matrix.smul_apply, Matrix.vecMulVec_apply, poweredRightRatio, Pi.star_apply,
      star_mul, star_star, smul_eq_mul]
    calc _ = (n⁻¹ * n⁻¹ * (A f y * star (A x y) * star (C f v) * C z v)) * (B x k * star (B z k)) *
          (star (B f k) * B f k) := by ring
      _ = _ := by rw [row, mul_one]
  rw [Finset.sum_congr rfl fun k _ => term k, ← Finset.mul_sum, orth]
  split_ifs with same
  · subst z
    have nLive : n ≠ 0 := by
      have : Nonempty I := ⟨x⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have cancel : n⁻¹ * n⁻¹ * n = n⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ nLive, mul_one]
    simp only [rightRatioBlock, Matrix.smul_apply, Matrix.vecMulVec_apply, poweredRightRatio, Pi.star_apply,
      star_mul, star_star, smul_eq_mul, ← hn]
    calc _ = (n⁻¹ * n⁻¹ * n) * (A f y * star (A x y) * star (C f v) * C x v) := by ring
      _ = _ := by rw [cancel]; ring
  · rw [mul_zero]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The merge of two right ratio slides** (Section 14, mirrored): if `Λ` slides through `P`
along the rectangle of `(A, B)` and `M` slides through `Q` along the rectangle of `(B, C)`, the product
reading slides through the successive passage along the rectangle of `(A, C)`. -/
theorem productReading_slide (A B C : Matrix I I ℂ) (bHadamard : B.IsHadamard)
    (P : Matrix (X × I) (I × X) ℂ) (Q : Matrix (Y × I) (I × Y) ℂ) (Λ : Matrix I X ℂ) (M : Matrix I Y ℂ)
    (pSlide : ∀ v y, rightRatioBlock A B v y * Λ = Λ * passageBlock P v y)
    (qSlide : ∀ v y, rightRatioBlock B C v y * M = M * passageBlock Q v y) (v y : I) :
    rightRatioBlock A C v y * productReading Λ M =
      productReading Λ M * passageBlock (successiveCarrierPassage P Q) v y := by
  ext f ⟨i', j'⟩
  have left (k : I) (i' : X) : (Λ * passageBlock P k y) f i' = ∑ x, rightRatioBlock A B k y f x * Λ x i' := by
    rw [← pSlide k y, Matrix.mul_apply]
  have right (k : I) (j' : Y) : (M * passageBlock Q v k) f j' = ∑ z, rightRatioBlock B C v k f z * M z j' := by
    rw [← qSlide v k, Matrix.mul_apply]
  have kron (P' : Matrix X X ℂ) (Q' : Matrix Y Y ℂ) :
      (productReading Λ M * (P' ⊗ₖ Q')) f (i', j') = (Λ * P') f i' * (M * Q') f j' := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [productReading, Matrix.of_apply, Matrix.kronecker_apply]
    ring
  have expand : (productReading Λ M * passageBlock (successiveCarrierPassage P Q) v y) f (i',j') =
      ∑ k, (Λ * passageBlock P k y) f i' * (M * passageBlock Q v k) f j' := by
    rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => kron _ _
  rw [expand]
  simp only [left, right]
  calc (rightRatioBlock A C v y * productReading Λ M) f (i', j')
      = ∑ x, rightRatioBlock A C v y f x * (Λ x i' * M x j') := by
        rw [Matrix.mul_apply]
        rfl
    _ = ∑ x, ∑ z, (∑ k, rightRatioBlock A B k y f x * rightRatioBlock B C v k f z) * (Λ x i' * M z j') := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [rightRatioBlock_merge A B C bHadamard, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
    _ = ∑ x, ∑ z, ∑ k, rightRatioBlock A B k y f x * Λ x i' * (rightRatioBlock B C v k f z * M z j') := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ x, ∑ k, ∑ z, rightRatioBlock A B k y f x * Λ x i' * (rightRatioBlock B C v k f z * M z j') :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ z, rightRatioBlock A B k y f x * Λ x i' * (rightRatioBlock B C v k f z * M z j') :=
        Finset.sum_comm
    _ = ∑ k, (∑ x, rightRatioBlock A B k y f x * Λ x i') * (∑ z, rightRatioBlock B C v k f z * M z j') := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul_sum]

end SymPlGH.CopyPartition
