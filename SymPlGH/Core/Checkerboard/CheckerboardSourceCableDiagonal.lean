module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCrossingBlocks
public import SymPlGH.Core.MixedProbeCableSpan

/-!
# The source crossing through a diagonal matrix unit

The source crossing passes through the diagonal inclusion into
the matrix host. The two rails use the same source on this
inclusion. Orthogonality of its rows forces the output to be
diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The cable acting on one input diagonal unit reads the
original source crossing at each output diagonal unit. -/
theorem mixedProbeBlock_sourceCrossing_diagonal {H : Matrix I I ℂ} (hadamard : H.IsHadamard)
    (y z b : I) :
    mixedProbeBlock (checkerboardSourceCrossing H) (checkerboardSourceCrossing H) y z
      (Matrix.single b b 1) = Matrix.diagonal (fun a => checkerboardSourceCrossing H (a,z) (y,b)) := by
  ext a c
  let q : ℂ := Fintype.card I
  have live : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let R := passageBlock (checkerboardSourceCrossing H)
  let factor := q⁻¹ * q⁻¹ * (H a y * star (H b y) * H b z * star (H c z))
  have entry (k : I) : (R k y * Matrix.single b b (1 : ℂ) * R k z) a c = R k y a b * R k z b c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro j _ off
      rw [Matrix.mul_single_apply_of_ne (1 : ℂ) b b a j off, zero_mul]
    · simp
  have value (k : I) : R k y a b * R k z b c = factor * (H c k * star (H a k)) := by
    have unit : H b k * star (H b k) = 1 := Unitary.mul_star_self_of_mem (hadamard.apply_mem b k)
    change passageBlock (checkerboardSourceCrossing H) k y a b *
      passageBlock (checkerboardSourceCrossing H) k z b c = _
    rw [checkerboardSourceCrossing_block_apply, checkerboardSourceCrossing_block_apply]
    change _ = (q⁻¹ * q⁻¹ * (H a y * star (H b y) * H b z * star (H c z))) * _
    calc
      _ = (factor * (H c k * star (H a k))) * (H b k * star (H b k)) := by
        dsimp only [factor, q]
        ring
      _ = _ := by rw [unit, mul_one]
  have row : (∑ k, H c k * star (H a k)) = q * (1 : Matrix I I ℂ) c a := by
    have read := congrArg (fun A : Matrix I I ℂ => A c a) hadamard.mul_conjTranspose
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] using read
  calc
    _ = ∑ k, (R k y * Matrix.single b b (1 : ℂ) * R k z : Matrix I I ℂ) a c := by
      rw [mixedProbeBlock_apply, Matrix.sum_apply]
    _ = ∑ k, factor * (H c k * star (H a k)) :=
      Finset.sum_congr rfl fun k _ => (entry k).trans (value k)
    _ = _ := by
      rw [← Finset.mul_sum, row]
      by_cases same : a = c
      · subst c
        rw [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
        change factor * q = passageBlock (checkerboardSourceCrossing H) z y a b
        rw [checkerboardSourceCrossing_block_apply]
        dsimp only [factor]
        change _ = q⁻¹ * (H a y * star (H a z)) * (star (H b y) * H b z)
        field_simp [live]
      · rw [Matrix.one_apply_ne (Ne.symm same), mul_zero, mul_zero, Matrix.diagonal_apply_ne _ same]

end SymPlGH.CopyPartition
