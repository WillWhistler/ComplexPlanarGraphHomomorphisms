module

public import SymPlGH.Core.PoweredSourceCubeRangeOverlap

/-!
# Pairings of the original mixed left ratios

The occupied chart pairs a ratio with the embedded class vector.
Summing each original input colour uses the original Hadamard
column orthogonality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

omit [DecidableEq C] in
/-- Reading a physical coefficient after applying the occupied chart
is the pairing with its one-colour verification vector. -/
theorem fieldRightVerification_pairing (J : Matrix C X ℂ) (c : C) (v : X → ℂ) :
    star (poweredRightVerification J c) ⬝ᵥ v = (J *ᵥ v) c := by
  rw [poweredRightVerification,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec,Pi.star_single,star_one,single_one_dotProduct]

omit [DecidableEq C] in
/-- A normalized left block reads the pairing with its actual chart
ratio and returns along that same ratio. -/
theorem fieldRatio_outer_action (u v : X → ℂ) (s : ℂ) :
    (s • Matrix.vecMulVec u (star u)) *ᵥ v = (s * (star u ⬝ᵥ v)) • u := by
  rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  funext x
  simp only [Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,smul_eq_mul]
  ring

/-- Resolving the original input label in a field-ratio pairing
uses the whole Hadamard column resolution on the original shore. -/
theorem fieldRatio_columnResolution (A B : Matrix C C ℂ) (hA : A.IsHadamard)
    (J : Matrix C X ℂ) (k w : C) (v : X → ℂ) :
    (∑ z, star (A z w) * (star (Jᴴ *ᵥ poweredLeftRatio A B z k) ⬝ᵥ v)) =
      (Fintype.card C : ℂ) * star (B k w) * (J *ᵥ v) w := by
  let t := J *ᵥ v
  have pair (z : C) : star (Jᴴ *ᵥ poweredLeftRatio A B z k) ⬝ᵥ v =
      ∑ y, A z y * (star (B k y) * t y) := by
    rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec]
    simp only [dotProduct,Pi.star_apply,poweredLeftRatio,star_mul,star_star,t]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have selected (y : C) : (∑ z, star (A z w) * A z y) =
      (Fintype.card C : ℂ) * if w = y then 1 else 0 := by
    have read := congrArg (fun M : Matrix C C ℂ => M w y) hA.conjTranspose_mul
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply] using read
  simp only [pair,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, ((∑ z, star (A z w) * A z y) * (star (B k y) * t y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp only [selected,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true,t]
      ring

end SymPlGH.CopyPartition
