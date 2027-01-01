module

public import SymPlGH.Core.PoweredSourceCubeMatched
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The corresponding left chart of the original power range

The right Gram fixes the coimage of the power. Its normalized
image carries the same occupied labels on the left, with the
same mass in the two Gram identities.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical ComplexOrder

variable {C X : Type*} [Fintype C] [Fintype X] [DecidableEq X]

/-- One right Gram determines the other occupied chart, with
both support identities needed to calibrate the source cube. -/
theorem powered_source_range_pair
    (D : Matrix C C ℂ) (J : Matrix C X ℂ) (s : ℂ)
    (js : Jᴴ * J = 1) (live : s ≠ 0) (real : star s = s)
    (gram : Dᴴ * D = (s*s) • (J * Jᴴ)) :
    let K := s⁻¹ • (D * J)
    Kᴴ * K = 1 ∧ D * (J * Jᴴ) = D ∧ (K * Kᴴ) * D = D ∧
      D * Dᴴ = (s*s) • (K * Kᴴ) := by
  intro K
  let Q := J * Jᴴ
  have idem : Q * Q = Q := by
    change (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ
    calc
      _ = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [js,Matrix.mul_one]
  have right : D * Q = D := by
    have kill : (Dᴴ * D) * (1-Q) = 0 := by
      rw [gram,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,idem,sub_self,smul_zero]
    have zero := (Matrix.conjTranspose_mul_self_mul_eq_zero D (1-Q)).mp kill
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at zero
    exact zero.symm
  have normalized : (s*s) * (s⁻¹*s⁻¹) = 1 := by
    calc
      _ = (s*s⁻¹) * (s*s⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ live,one_mul]
  have isi : Kᴴ * K = 1 := by
    have gramImage : (D * J)ᴴ * (D * J) = (s*s) • (1 : Matrix X X ℂ) := by
      rw [Matrix.conjTranspose_mul]
      calc
        _ = Jᴴ * (Dᴴ * D) * J := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [gram,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc Jᴴ J Jᴴ,js,
            Matrix.one_mul,js]
    have invNormalized : s⁻¹ * (s⁻¹ * (s*s)) = 1 := by
      calc
        _ = (s*s) * (s⁻¹*s⁻¹) := by ring
        _ = _ := normalized
    dsimp only [K]
    simp only [Matrix.conjTranspose_smul,star_inv₀,real,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      gramImage,invNormalized,one_smul]
  have imageRead : (D * J) * (D * J)ᴴ = D * Dᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (D * (J * Jᴴ)) * Dᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show D * (J * Jᴴ) = D from right]
  have leftGram : D * Dᴴ = (s*s) • (K * Kᴴ) := by
    dsimp only [K]
    simp only [Matrix.conjTranspose_smul,star_inv₀,real,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      imageRead,normalized,one_smul]
  have left : (K * Kᴴ) * D = D := by
    apply smul_right_injective (M := Matrix C C ℂ) (mul_ne_zero live live)
    change (s*s) • ((K*Kᴴ)*D) = (s*s) • D
    rw [← Matrix.smul_mul, ← leftGram,Matrix.mul_assoc,gram,Matrix.mul_smul,right]
  exact ⟨isi,right,left,leftGram⟩

end SymPlGH.CopyPartition
