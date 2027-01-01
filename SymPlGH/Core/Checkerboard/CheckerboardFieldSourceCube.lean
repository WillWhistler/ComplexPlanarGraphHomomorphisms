module

public import SymPlGH.Core.Checkerboard.CheckerboardFieldCubeCalibration

/-!
# The source-changing cube on a field range

For each desired output colour, choose an occupied left ratio.
Together with the copied right colour, it verifies the source
crossing at the original output unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [DecidableEq X]

local notation "n" => (Fintype.card C : ℂ)

omit [Nonempty C] [DecidableEq X] in
private theorem fieldLeftRatio_rowResolution (A B : Matrix C C ℂ)
    (hA : A.IsHadamard) (hB : B.IsHadamard) (x k f : C) :
    star (poweredLeftRatio A B x k) ⬝ᵥ poweredLeftRatio A B x f =
      if k = f then n else 0 := by
  have row := congrArg (fun M : Matrix C C ℂ => M f k) hB.mul_conjTranspose
  have read : (∑ y, B f y * star (B k y)) = n * if k = f then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,eq_comm] using row
  calc
    _ = ∑ y, (A x y * star (A x y)) * (B f y * star (B k y)) := by
      simp only [poweredLeftRatio,dotProduct,Pi.star_apply,star_mul,star_star]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [Unitary.mul_star_self_of_mem (hA.apply_mem x _),one_mul,read,mul_ite,mul_one,mul_zero]

/-- The two marked passages give the field cube from their
ratio tests and the source-preserving doubled host cube. -/
theorem checkerboardFieldSourceCube_of_ratioTests
    (J : Matrix C X ℂ) (iso : Jᴴ * J = 1)
    (A B : Matrix C C ℂ) (hA : A.IsHadamard) (hB : B.IsHadamard)
    (L R : Matrix (X × C) (C × X) ℂ)
    (leftBlock : ∀ k z,
      let v := Jᴴ *ᵥ poweredLeftRatio A B z k
      passageBlock L k z = n⁻¹ • vecMulVec v (star v))
    (rightHerm : ∀ i j, (passageBlock R i j).IsHermitian)
    (right_copy : ∀ l w, passageBlock R l w *ᵥ poweredRightVerification J w =
      if l = w then poweredRightVerification J w else 0)
    (ratioCases : ∀ z k, let r := poweredLeftRatio A B z k
      (J * Jᴴ) *ᵥ r = r ∨ (J * Jᴴ) *ᵥ r = 0)
    (retained : ∀ f, ∃ x, (J * Jᴴ) *ᵥ poweredLeftRatio A B x f = poweredLeftRatio A B x f)
    (host :
      successiveCablePassage (mixedProbePassage L L) (mixedProbePassage R R) *
        (checkerboardSourceCrossing A ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) =
      ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ checkerboardSourceCrossing A) *
        successiveCablePassage (mixedProbePassage R R) (mixedProbePassage L L)) :
    successiveCablePassage L R * (checkerboardSourceCrossing A ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing B) * successiveCablePassage R L := by
  apply checkerboardSourceCube_of_shiftedCalibratedHost L R _ _ rightHerm ?_ host
  intro f c
  obtain ⟨x,kept⟩ := retained f
  let p := Jᴴ *ᵥ poweredLeftRatio A B x f
  let q := poweredRightVerification J c
  refine ⟨x,p,q,?_,?_,?_,?_⟩
  · intro k
    let v := Jᴴ *ᵥ poweredLeftRatio A B x k
    have coeff : star v ⬝ᵥ p = if k = f then n else 0 := by
      change star (Jᴴ *ᵥ poweredLeftRatio A B x k) ⬝ᵥ (Jᴴ *ᵥ poweredLeftRatio A B x f) = _
      rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec,kept,fieldLeftRatio_rowResolution A B hA hB x k f]
    rw [leftBlock k x,fieldRatio_outer_action,coeff]
    split_ifs with same
    · subst k
      change (n⁻¹ * n) • p = p
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]
    · simp only [mul_zero,zero_smul]
  · intro l
    by_cases same : l = c
    · simpa only [ite_eq_left same,q] using right_copy l c
    · simpa only [ite_eq_right same,q] using right_copy l c
  · rw [checkerboardFieldVerification_overlap J A B x f c kept]
    have live {z : ℂ} (unit : star z * z = 1) : z ≠ 0 := by
      intro zero
      rw [zero,mul_zero] at unit
      exact zero_ne_one unit
    exact mul_ne_zero (star_ne_zero.mpr (live (Unitary.star_mul_self_of_mem (hA.apply_mem x c))))
      (live (Unitary.star_mul_self_of_mem (hB.apply_mem f c)))
  · intro k l
    exact checkerboardFieldSourceCube_calibration J iso A B hA hB L R leftBlock rightHerm right_copy
      ratioCases x f c k l kept

end SymPlGH.CopyPartition
