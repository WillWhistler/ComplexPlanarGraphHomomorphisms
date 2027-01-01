module

public import SymPlGH.Core.DoubleHadamardPassageChart

/-!
# Transport of the charged class projections

The right colour chart expresses each code block as an
outer product in every fine class. The normalized source
sends its coefficient column to a row-wise Hadamard ratio.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D L : Type*} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

/-- The row ratio for an input and output code label. -/
def hadamardCodeRatio (K : Matrix D D ℂ) (i j : D) : Matrix D Unit ℂ :=
  Matrix.of fun x _ => K x i * star (K x j)

/-- The coefficients of the ratio in the unnormalized column basis. -/
def hadamardCodeOverlap (K : Matrix D D ℂ) (i j : D) : Matrix D Unit ℂ :=
  (Fintype.card D : ℂ)⁻¹ • (Kᴴ * hadamardCodeRatio K i j)

/-- The right carrier block at code input `i` and code output `j`. -/
def doubleHadamardChargedBlock (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ) (i j : D) :
    Matrix (D × L) (D × L) ℂ :=
  let F := doubleHadamardColumnChart A
  let W := Matrix.blockDiagonal fun l => hadamardCodeOverlap (K l) i j * (hadamardCodeOverlap (K l) i j)ᴴ
  Fᴴ * W * F

/-- Multiplying the coefficient column by the normalized source
factor gives the normalized row ratio. -/
theorem hadamardCodeOverlap_mul (K : Matrix D D ℂ) (hadamard : K.IsHadamard) (i j : D) :
    (hadamardClassScale D • K) * hadamardCodeOverlap K i j =
      hadamardClassScale D • hadamardCodeRatio K i j := by
  have card : (Fintype.card D : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  unfold hadamardCodeOverlap
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hadamard.mul_conjTranspose,
    Matrix.smul_mul, Matrix.one_mul]
  simp only [smul_smul, inv_mul_cancel₀ card, mul_one]

/-- The source transports the charged block to the direct sum of
the projections on the normalized row ratios. -/
theorem doubleHadamardSource_transportChargedBlock
    (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hadamardK : ∀ l, (K l).IsHadamard) (hadamardA : ∀ j, (A j).IsHadamard) (i j : D) :
    let U := doubleHadamardSource K A
    let v := fun l => hadamardClassScale D • hadamardCodeRatio (K l) i j
    U * doubleHadamardChargedBlock K A i j * Uᴴ =
      Matrix.blockDiagonal fun l => v l * (v l)ᴴ := by
  let U := doubleHadamardSource K A
  let F := doubleHadamardColumnChart A
  let w := fun l => hadamardCodeOverlap (K l) i j
  let W := Matrix.blockDiagonal fun l => w l * (w l)ᴴ
  let S := U * Fᴴ
  let B := fun l => hadamardClassScale D • K l
  let v := fun l => hadamardClassScale D • hadamardCodeRatio (K l) i j
  have read : S = Matrix.blockDiagonal B := doubleHadamardSource_mul_chartAdjoint K A hadamardA
  have placed (l : L) : B l * (w l * (w l)ᴴ) * (B l)ᴴ = v l * (v l)ᴴ := by
    calc
      _ = (B l * w l) * (B l * w l)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [show B l * w l = v l from hadamardCodeOverlap_mul (K l) (hadamardK l) i j]
  change U * (Fᴴ * W * F) * Uᴴ = _
  calc
    _ = S * W * Sᴴ := by
      simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by
      rw [read, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
      exact congrArg Matrix.blockDiagonal (funext placed)

end SymPlGH.CopyPartition
