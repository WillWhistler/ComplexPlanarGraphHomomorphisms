module

public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# Compressing a special dagger Frobenius product to orthonormal coordinates (Lemma 13.19)

See Lemma 13.19: the regular part `K = OA` of the frame is a special dagger Frobenius
algebra. A special dagger Frobenius product `m` with unit `η` and identity a projection `P`
(`SpecialDaggerFrobeniusMatrix m η P`), supported on `P` (`P m = m`, `m (P ⊗ P) = m`,
`P η = η`), compresses to orthonormal coordinates `ι` of the range of `P` (`ι^* ι = 1`,
`ι ι^* = P`): `ι^* m (ι ⊗ ι)` with unit `ι^* η` is special dagger Frobenius with identity `1`
(`specialDaggerFrobeniusMatrix_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

/-- `(A ⊗ₖ A)` after inserting `v` on the left is inserting `A v` on the left after `A`. -/
theorem kronecker_mul_insertLeftUnit (A : Matrix X (Fin k) ℂ) (v : Matrix (Fin k) Unit ℂ) :
    (A ⊗ₖ A) * insertLeftUnit v = insertLeftUnit (A * v) * A := by
  ext ⟨p, q⟩ b
  simp [insertLeftUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `(A ⊗ₖ A)` after inserting `v` on the right is inserting `A v` on the right after `A`. -/
theorem kronecker_mul_insertRightUnit (A : Matrix X (Fin k) ℂ) (v : Matrix (Fin k) Unit ℂ) :
    (A ⊗ₖ A) * insertRightUnit v = insertRightUnit (A * v) * A := by
  ext ⟨p, q⟩ b
  simp [insertRightUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Compressing `m` by an isometry `ι` and multiplying the first pair is `(ιᴴ ⊗ₖ ιᴴ)`, then the
    multiplication of the first pair by `m`, then `ι ⊗ₖ (ι ⊗ₖ ι)`. -/
theorem multiplyFirstPair_compress (m : Matrix X (X × X) ℂ) (ι : Matrix X (Fin k) ℂ)
    (iso : ιᴴ * ι = 1) :
    multiplyFirstPair (ιᴴ * m * (ι ⊗ₖ ι)) = (ιᴴ ⊗ₖ ιᴴ) * multiplyFirstPair m * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
  ext ⟨i, j⟩ ⟨a, b, d⟩
  have hiso : ∀ j d, ∑ q, star (ι q j) * ι q d = if j = d then 1 else 0 := by
    intro j d
    have := congrFun (congrFun iso j) d
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp [multiplyFirstPair, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [show ∀ S : ℂ, (if j = d then S else 0) = (∑ q, star (ι q j) * ι q d) * S by
    intro S; rw [hiso]; split_ifs <;> simp]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x3 _ => ?_
  simp only [Complex.star_def]
  ring

/-- **A supported special dagger Frobenius product compresses to orthonormal coordinates.** -/
theorem specialDaggerFrobeniusMatrix_compress (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (P : Matrix X X ℂ) (base : SpecialDaggerFrobeniusMatrix m η P) (hPm : P * m = m)
    (hmP : m * (P ⊗ₖ P) = m) (hPη : P * η = η) (ι : Matrix X (Fin k) ℂ) (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = P) :
    SpecialDaggerFrobeniusMatrix (ιᴴ * m * (ι ⊗ₖ ι)) (ιᴴ * η) 1 := by
  have hPP : (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) = P ⊗ₖ P := by rw [← mul_kronecker_mul, range]
  have hmPP : m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ)) = m := by rw [hPP, hmP]
  have hιP : ιᴴ * P = ιᴴ := by rw [← range, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have hPι : P * ι = ι := by rw [← range, Matrix.mul_assoc, iso, Matrix.mul_one]
  have hmadj : mᴴ * P = mᴴ := by
    have := congrArg conjTranspose hPm
    rwa [conjTranspose_mul, show Pᴴ = P by rw [← range, conjTranspose_mul, conjTranspose_conjTranspose]]
      at this
  constructor
  · rw [Matrix.mul_assoc (ιᴴ * m), kronecker_mul_insertLeftUnit, ← Matrix.mul_assoc ι, range, hPη,
      ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ, base.leftUnit, hιP, iso]
  · rw [Matrix.mul_assoc (ιᴴ * m), kronecker_mul_insertRightUnit, ← Matrix.mul_assoc ι, range, hPη,
      ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ, base.rightUnit, hιP, iso]
  · calc ιᴴ * m * (ι ⊗ₖ ι) * multiplyFirstPair (ιᴴ * m * (ι ⊗ₖ ι))
        = ιᴴ * (m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ))) * multiplyFirstPair m * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
          rw [multiplyFirstPair_compress m ι iso]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * (m * multiplyFirstPair m) * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
          rw [hmPP]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * (m * ((1 : Matrix X X ℂ) ⊗ₖ m)) * (ι ⊗ₖ (ι ⊗ₖ ι)) := by rw [base.assoc]
      _ = ιᴴ * m * (ι ⊗ₖ ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (ιᴴ * m * (ι ⊗ₖ ι))) := by
          rw [Matrix.mul_assoc (ιᴴ * m) (ι ⊗ₖ ι), ← mul_kronecker_mul,
            Matrix.mul_one, show ι * (ιᴴ * m * (ι ⊗ₖ ι)) = m * (ι ⊗ₖ ι) by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, range, hPm],
            show ι ⊗ₖ (m * (ι ⊗ₖ ι)) = ((1 : Matrix X X ℂ) ⊗ₖ m) * (ι ⊗ₖ (ι ⊗ₖ ι)) by
              rw [← mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker]
    calc ιᴴ * m * (ι ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * (mᴴ * ιᴴᴴ))
        = ιᴴ * (m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ))) * mᴴ * ι := by
          rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmPP, Matrix.mul_assoc ιᴴ, base.special, hιP, iso]
  · have hPadj : Pᴴ = P := by rw [← range, conjTranspose_mul, conjTranspose_conjTranspose]
    have hPPm : (P ⊗ₖ P) * mᴴ = mᴴ := by
      have := congrArg conjTranspose hmP
      rwa [conjTranspose_mul, conjTranspose_kronecker, hPadj] at this
    calc (ιᴴ * m * (ι ⊗ₖ ι))ᴴ * (ιᴴ * m * (ι ⊗ₖ ι))
        = (ιᴴ ⊗ₖ ιᴴ) * ((mᴴ * P) * m) * (ι ⊗ₖ ι) := by
          rw [← range]
          simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (ιᴴ ⊗ₖ ιᴴ) * (multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ mᴴ)) * (ι ⊗ₖ ι) := by
          rw [hmadj, base.frobenius, conjTranspose_kronecker, conjTranspose_one]
      _ = multiplyFirstPair (ιᴴ * m * (ι ⊗ₖ ι)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (ιᴴ * m * (ι ⊗ₖ ι)))ᴴ := by
          have hc : (ι ⊗ₖ ι) * (ιᴴ * m * (ι ⊗ₖ ι))ᴴ = mᴴ * ι := by
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
              conjTranspose_kronecker, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, hPPm]
          rw [multiplyFirstPair_compress m ι iso, conjTranspose_kronecker, conjTranspose_one,
            Matrix.mul_assoc _ (ι ⊗ₖ (ι ⊗ₖ ι)), ← mul_kronecker_mul, Matrix.mul_one, hc,
            show ι ⊗ₖ (mᴴ * ι) = ((1 : Matrix X X ℂ) ⊗ₖ mᴴ) * (ι ⊗ₖ ι) by
              rw [← mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Frames
