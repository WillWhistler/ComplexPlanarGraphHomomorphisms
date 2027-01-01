module

public import SymPlGH.Paper.Section15PiecesPartialTraces1572

/-!
# Reflection of a projection through the closure of a transported string
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {I W Y : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype Y] [DecidableEq Y]

/-- A carried tail with the prescribed support is a projection if its transport
agrees with a commuting projection on the first factor. Taking the partial trace
of the adjoint absorption identity works for every nonzero complex weight. -/
theorem chart_fixed_reflect (D : Matrix I (W × Y) ℂ) (K C : Matrix I I ℂ)
    (A E : Matrix W W ℂ)
    (hd : Dᴴ * D = 1) (hd' : D * Dᴴ = 1)
    (hk : K * K = K) (hk' : Kᴴ = K) (hc : C * C = C) (hc' : Cᴴ = C)
    (hcomm : K * C = C * K)
    (htp : K * C = K * D * (A ⊗ₖ (1 : Matrix Y Y ℂ)) * Dᴴ)
    {r : ℂ} (htr : Codes.ptrR (Dᴴ * K * D) = r • E) (hr : r ≠ 0) (he : E * A = A) :
    A * A = A ∧ Aᴴ = A := by
  let T := A ⊗ₖ (1 : Matrix Y Y ℂ)
  let B := Dᴴ * K * D
  let H := Dᴴ * (K * C) * D
  have hmul (X Z : Matrix I I ℂ) :
      Dᴴ * X * D * (Dᴴ * Z * D) = Dᴴ * (X * Z) * D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ D Dᴴ, hd', Matrix.mul_one,
      Matrix.mul_assoc Dᴴ X Z]
  have hBH : B * H = H := by
    unfold B H
    rw [hmul, ← Matrix.mul_assoc K K, hk]
  have hHH : H * H = H := by
    unfold H
    rw [hmul, Matrix.mul_assoc K C, ← Matrix.mul_assoc C K C, ← hcomm,
      Matrix.mul_assoc K C C, hc, ← Matrix.mul_assoc K K, hk]
  have hBT : B * T = H := by
    unfold B H T
    simp only [htp, Matrix.mul_assoc, hd, Matrix.mul_one]
  have hB : Bᴴ = B := by
    unfold B
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hk', Matrix.mul_assoc]
  have hH : Hᴴ = H := by
    unfold H
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, hc', hk', ← hcomm, Matrix.mul_assoc Dᴴ (K * C) D]
  have ht : Tᴴ * H = H := by
    have h := congrArg Matrix.conjTranspose hBT
    rw [Matrix.conjTranspose_mul, hB, hH] at h
    calc
      _ = Tᴴ * (B * H) := by rw [hBH]
      _ = _ := by rw [← Matrix.mul_assoc, h, hHH]
  have htrH : Codes.ptrR H = r • A := by
    rw [← hBT, codes_ptrR_mul_kron_one, htr, Matrix.smul_mul, he]
  have hA : Aᴴ * A = A := by
    have h := congrArg Codes.ptrR ht
    unfold T at h
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, codes_ptrR_kron_one_mul,
      htrH, Matrix.mul_smul] at h
    exact smul_right_injective _ hr h
  have ha := congrArg Matrix.conjTranspose hA
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA] at ha
  exact ⟨by rwa [← ha] at hA, ha.symm⟩

end SymPlGH.Paper.Section15Steps
