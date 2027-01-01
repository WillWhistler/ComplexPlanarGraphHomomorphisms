module

public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.MixedProbeCablePoint
public import SymPlGH.Core.PoweredSourceCubeRangeOverlap
public import SymPlGH.Problem.WeightedFieldCurrent

/-!
# Copied columns in the mixed field cable

The original field column resolves in the two Hadamard ratio bases.
The first source block selects the same colour in this resolution,
and the second source block leaves only the copied probe label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

local notation "n" => (Fintype.card I : ℂ)

omit [DecidableEq I] [Nonempty I] in
/-- The exact conjugated column resolves into mixed rank-one
matrices at the original selected colour. -/
theorem fieldCurrent_mapStar_sum_ratio (A B : Matrix I I ℂ) (f : I → ℂ) (y : I) :
    (fieldCurrent (starRingEnd ℂ) A B f y).map (starRingEnd ℂ) =
      ∑ k, (star (f k) * n⁻¹) •
        vecMulVec (poweredRightRatio A A y k) (star (poweredRightRatio B B y k)) := by
  ext x z
  simp only [Matrix.map_apply,starRingEnd_apply,fieldCurrent,fieldCycleTable,star_mul,star_inv₀,
    star_natCast,star_sum,star_star,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Pi.star_apply,poweredRightRatio,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem sourceBlock_fixes_ratio {A : Matrix I I ℂ} (hA : A.IsHadamard) (k y : I) :
    passageBlock (checkerboardSourceCrossing A) k y *ᵥ poweredRightRatio A A y k =
      poweredRightRatio A A y k := by
  let v := poweredRightRatio A A y k
  have unit (x : I) : star (v x) * v x = 1 := by
    calc
      _ = (star (A x y) * A x y) * (A x k * star (A x k)) := by
        simp only [v,poweredRightRatio,star_mul,star_star]
        ring
      _ = _ := by
        rw [Unitary.star_mul_self_of_mem (hA.apply_mem x y),
          Unitary.mul_star_self_of_mem (hA.apply_mem x k),mul_one]
  have norm : star v ⬝ᵥ v = n := by
    simp only [dotProduct,Pi.star_apply,unit,Finset.sum_const,Finset.card_univ,nsmul_one]
  have block : passageBlock (checkerboardSourceCrossing A) k y = n⁻¹ • vecMulVec v (star v) := by
    ext x z
    rw [checkerboardSourceCrossing_block_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    simp only [v,poweredRightRatio,Pi.star_apply,star_mul,star_star]
    ring
  rw [block,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,norm]
  funext x
  have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,smul_eq_mul]
  change n⁻¹ * (v x * n) = v x
  rw [← mul_assoc,mul_right_comm,inv_mul_cancel₀ live,one_mul]

/-- The mixed cable has the copied column at the original field
colour, for two independently prescribed Hadamard powers. -/
theorem fieldCurrent_conjugate_copiedColumn {A B : Matrix I I ℂ}
    (hA : A.IsHadamard) (hB : B.IsHadamard) (f : I → ℂ) (y j : I) :
    let F := (fieldCurrent (starRingEnd ℂ) A B f y).map (starRingEnd ℂ)
    mixedProbeBlock (checkerboardSourceCrossing A) (checkerboardSourceCrossing B) y j F =
      if j = y then F else 0 := by
  intro F
  let L k y := passageBlock (checkerboardSourceCrossing A) k y
  let R k y := passageBlock (checkerboardSourceCrossing B) k y
  let u k := poweredRightRatio A A y k
  let v k := poweredRightRatio B B y k
  let s k := star (f k) * n⁻¹
  let T k := s k • vecMulVec (u k) (star (v k))
  have left (k t : I) : L k y *ᵥ u t = if k = t then u t else 0 := by
    have fixed : L t y *ᵥ u t = u t := sourceBlock_fixes_ratio hA t y
    rw [← fixed,Matrix.mulVec_mulVec]
    change (L k y * L t y) *ᵥ u t = _
    rw [show L k y * L t y = if k = t then L k y else 0 from
      (checkerboardSourceCrossing_blocks hA).columnProduct y k t]
    split_ifs with same
    · subst k
      simp only [fixed]
    · simp only [zero_mulVec]
  have right (k : I) : star (v k) ᵥ* R k j = if j = y then star (v k) else 0 := by
    have fixed : R k y *ᵥ v k = v k := sourceBlock_fixes_ratio hB k y
    have row : R k j *ᵥ v k = if j = y then v k else 0 := by
      rw [← fixed,Matrix.mulVec_mulVec]
      change (R k j * R k y) *ᵥ v k = _
      rw [show R k j * R k y = if j = y then R k j else 0 from
        (checkerboardSourceCrossing_blocks hB).rowProduct k j y]
      split_ifs with same
      · subst j
        simp only [fixed]
      · simp only [zero_mulVec]
    have herm : (R k j)ᴴ = R k j := (checkerboardSourceCrossing_blocks hB).hermitian k j
    rw [← herm,← Matrix.star_mulVec,row]
    split_ifs <;> simp only [star_zero]
  have expanded : F = ∑ k, T k := fieldCurrent_mapStar_sum_ratio A B f y
  have terms (k : I) : L k y * F * R k j = if j = y then T k else 0 := by
    rw [expanded,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_eq_single k]
    · simp only [T,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
        left,ite_true,right]
      split_ifs <;> simp only [vecMulVec_zero,smul_zero]
    · intro t _ other
      simp only [T,Matrix.mul_smul,Matrix.mul_vecMulVec,left,Ne.symm other,
        ite_false,zero_vecMulVec,smul_zero,zero_mul]
    · simp
  rw [mixedProbeBlock_apply]
  change (∑ k, L k y * F * R k j) = _
  simp only [terms]
  split_ifs <;> simp only [expanded,Finset.sum_const_zero]

/-- The same copied column under the flattened matrix cable. -/
theorem fieldCurrent_conjugate_copiedColumn_vector {A B : Matrix I I ℂ}
    (hA : A.IsHadamard) (hB : B.IsHadamard) (f : I → ℂ) (y j : I) :
    let F := (fieldCurrent (starRingEnd ℂ) A B f y).map (starRingEnd ℂ)
    passageBlock (mixedProbePassage (checkerboardSourceCrossing A) (checkerboardSourceCrossing B)) j y *ᵥ
      entries F = if j = y then entries F else 0 := by
  intro F
  rw [mixedProbePassage_block_mulVec,fieldCurrent_conjugate_copiedColumn hA hB]
  split_ifs <;> rfl

end SymPlGH.TwoSorted
