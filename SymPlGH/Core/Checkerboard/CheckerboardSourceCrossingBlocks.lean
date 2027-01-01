module

public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
public import SymPlGH.Core.MixedProbeCopyNaturality

/-!
# The literal block and unit reads of the source crossing
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A fixed probe input and output give a Gram block on the
original host colours. -/
theorem checkerboardSourceCrossing_block_apply (H : Matrix C C ℂ) (k i x b : C) :
    passageBlock (checkerboardSourceCrossing H) k i x b =
      (Fintype.card C : ℂ)⁻¹ * (H x i * star (H x k)) * (star (H b i) * H b k) := by
  simp only [passageBlock,checkerboardSourceCrossing,Matrix.of_apply,
    checkerboardEncoderPhase_apply,star_mul,star_star]
  ring

/-- Every block of the source crossing is Hermitian. -/
theorem checkerboardSourceCrossing_block_hermitian (H : Matrix C C ℂ) (k i : C) :
    Matrix.IsHermitian (passageBlock (checkerboardSourceCrossing H) k i) := by
  ext x b
  simp only [Matrix.conjTranspose_apply,checkerboardSourceCrossing_block_apply,
    star_mul,star_star,star_inv₀,star_natCast]
  ring

variable [Nonempty C]

/-- The uniform host leg passes with an unchanged probe colour. -/
theorem checkerboardSourceCrossing_hostUnit {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    (k i : C) :
    passageBlock (checkerboardSourceCrossing H) k i *ᵥ (1 : C → ℂ) =
      if k = i then 1 else 0 := by
  have live : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have col : (∑ b, star (H b i) * H b k) =
      (Fintype.card C : ℂ) * (1 : Matrix C C ℂ) i k := by
    have h := congrArg (fun A : Matrix C C ℂ => A i k) hadamard.conjTranspose_mul
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul] using h
  funext x
  simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,
    checkerboardSourceCrossing_block_apply,← Finset.mul_sum,col]
  by_cases same : k = i
  · subst k
    rw [ite_eq_left rfl,Matrix.one_apply_eq,mul_one,
      Unitary.mul_star_self_of_mem (hadamard.apply_mem x i),mul_one,inv_mul_cancel₀ live,Pi.one_apply]
  · simp only [ite_eq_right same,Matrix.one_apply_ne (Ne.symm same),mul_zero,Pi.zero_apply]

/-- Summing over the original probe colour gives the identity
on the host, by row orthogonality of the same Hadamard matrix. -/
theorem checkerboardSourceCrossing_probeUnit {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
    (k : C) : ∑ i, passageBlock (checkerboardSourceCrossing H) k i = 1 := by
  have live : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x b
  have row : (∑ i, H x i * star (H b i)) =
      (Fintype.card C : ℂ) * (1 : Matrix C C ℂ) x b := by
    have h := congrArg (fun A : Matrix C C ℂ => A x b) hadamard.mul_conjTranspose
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul] using h
  have term (i : C) : passageBlock (checkerboardSourceCrossing H) k i x b =
      ((Fintype.card C : ℂ)⁻¹ * (star (H x k) * H b k)) * (H x i * star (H b i)) := by
    rw [checkerboardSourceCrossing_block_apply]
    ring
  simp only [Matrix.sum_apply,term,← Finset.mul_sum,row]
  by_cases same : x = b
  · subst b
    rw [Matrix.one_apply_eq,mul_one,Unitary.star_mul_self_of_mem (hadamard.apply_mem x k),
      mul_one,inv_mul_cancel₀ live]
  · rw [Matrix.one_apply_ne same,mul_zero,mul_zero]

end SymPlGH.CopyPartition
