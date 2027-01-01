module

public import SymPlGH.Core.PoweredSourceRatioBlocks
public import SymPlGH.Core.GradedRightCarryChart

/-!
# The transparent units in an equal-source ratio crossing

The two Hadamard row vectors agree on the diagonal and are orthogonal
off it. The equal-source ratio therefore passes the uniform carrier
unchanged through the original probe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- One equal-source ratio passage fixes the uniform carrier vector on each
diagonal probe block and has zero off-diagonal action on that vector. -/
theorem poweredSelfRatioPassage_uniform
    (B : Matrix I I ℂ) (hadamard : B.IsHadamard)
    (S : Matrix (I × I) (I × I) ℂ)
    (read : ∀ z x, passageBlock S z x = (Fintype.card I : ℂ)⁻¹ •
      vecMulVec (poweredLeftRatio B B x z) (star (poweredLeftRatio B B x z)))
    (z x : I) :
    passageBlock S z x *ᵥ (fun _ => 1) = if z = x then ((fun _ => 1) : I → ℂ) else 0 := by
  let n := (Fintype.card I : ℂ)
  have pairing : star (poweredLeftRatio B B x z) ⬝ᵥ (fun _ => 1) =
      if z = x then n else 0 := by
    have h := congrArg (fun A : Matrix I I ℂ => A x z) hadamard.mul_conjTranspose
    simpa [poweredLeftRatio, n, Matrix.mul_apply, Matrix.one_apply, dotProduct, eq_comm] using h
  rw [read, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, pairing]
  by_cases same : z = x
  · subst z
    have ratio : poweredLeftRatio B B x x = (fun _ => 1) := by
      funext i
      exact (Unitary.mem_iff.mp (hadamard.apply_mem x i)).1
    rw [ite_eq_left rfl, ite_eq_left rfl, ratio]
    funext i
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, one_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [ite_eq_right same, ite_eq_right same]
    funext i
    simp

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The neutral class inclusion is constant on each fibre, so it
sends the uniform class state to the uniform original state with its
exact nonzero chart factor. -/
theorem phasedClassChart_neutral_uniform (f : I → J) (width : ℕ) :
    phasedClassChart f width (fun _ => 1) *ᵥ (fun _ => 1) =
      (((Real.sqrt (width : ℝ) : ℝ) : ℂ)⁻¹) • (fun _ => 1) := by
  funext x
  change (∑ j, phasedClassChart f width (fun _ => 1) x j * 1) = _
  simp [phasedClassChart]

end SymPlGH.CopyPartition
