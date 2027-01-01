module

public import SymPlGH.Paper.Section15StepsLiftsMapRuleRange
public import SymPlGH.Paper.Section15StepsLiftsCrossLaws

/-!
# Section 15.11, Lemma 15.48 ((10d)): a passage on a range carried by a multiple of a partial isometry

If `F^* F = ν P` with `ν ≠ 0` real and `P` idempotent, and `c` is a passage of a label wire `D` on the range of `P`,
then `ν⁻¹ (F ⊗ 1) c (1 ⊗ F^*)` is a passage on the range of `ν⁻¹ F F^*`. The second way through `Z` is carried
into the padded string `T_Y⁺` in this way by the realised padding `ρ_Y⁺`.

* `passageBlock_scaled_carry`, `PassageOnRange.carry_scaled`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {X X' D : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype D] [DecidableEq D]

theorem passageBlock_scaled_carry (κ : ℂ) (F : Matrix X' X ℂ) (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (κ • ((F ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ))) a b =
      κ • (F * passageBlock c a b * Fᴴ) := by
  ext t t'
  simp only [passageBlock, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, smul_eq_mul]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **A multiple of a partial isometry carries a passage on a range**: if `F^* F = ν P` with `P` idempotent and `c`
is a passage on the range of `P`, then `ν⁻¹ (F ⊗ 1) c (1 ⊗ F^*)` is a passage on the range of `ν⁻¹ F F^*`. -/
theorem PassageOnRange.carry_scaled (F : Matrix X' X ℂ) (ν : ℝ) (hν : ν ≠ 0) {P : Matrix X X ℂ}
    (hF : Fᴴ * F = (ν : ℂ) • P) (hP : P * P = P) {c : Matrix (X × D) (D × X) ℂ} (h : PassageOnRange P c) :
    PassageOnRange (((ν : ℂ)⁻¹) • (F * Fᴴ))
      (((ν : ℂ)⁻¹) • ((F ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ))) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hstar : star ((ν : ℂ)⁻¹) = (ν : ℂ)⁻¹ := ofReal_inv_star ν
  have hPh : Pᴴ = P := by
    have k := congrArg conjTranspose hF
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hF, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal] at k
    exact (smul_right_injective _ hν' k).symm
  have hFP : F * P = F := by
    have key : (F - F * P)ᴴ * (F - F * P) = 0 := by
      rw [conjTranspose_sub, conjTranspose_mul, hPh]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      rw [hF, show P * Fᴴ * F = P * (Fᴴ * F) by rw [Matrix.mul_assoc], hF,
        show Fᴴ * (F * P) = (Fᴴ * F) * P by rw [Matrix.mul_assoc], hF,
        show P * Fᴴ * (F * P) = P * (Fᴴ * F) * P by simp only [Matrix.mul_assoc], hF]
      simp only [Matrix.mul_smul, Matrix.smul_mul, hP]
      abel
    exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp key)).symm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hcP : c * ((1 : Matrix D D ℂ) ⊗ₖ P) = c := mul_kron_of_blocks_right fun a b => (h3 a b).1
  have hPc : (P ⊗ₖ (1 : Matrix D D ℂ)) * c = c := kron_mul_of_blocks_left fun a b => (h3 a b).2
  have hFF : (Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (F ⊗ₖ (1 : Matrix D D ℂ)) = (ν : ℂ) • (P ⊗ₖ (1 : Matrix D D ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hF, Matrix.one_mul, Matrix.smul_kronecker]
  have hFF' : ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ F) =
      (ν : ℂ) • ((1 : Matrix D D ℂ) ⊗ₖ P) := by
    rw [← Matrix.mul_kronecker_mul, hF, Matrix.one_mul, Matrix.kronecker_smul]
  have blk : ∀ a b, passageBlock (((ν : ℂ)⁻¹) • ((F ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ))) a b =
      ((ν : ℂ)⁻¹) • (F * passageBlock c a b * Fᴴ) := passageBlock_scaled_carry _ F c
  have mulBP : ∀ B B' : Matrix X X ℂ, B * P = B →
      (((ν : ℂ)⁻¹) • (F * B * Fᴴ)) * (((ν : ℂ)⁻¹) • (F * B' * Fᴴ)) = ((ν : ℂ)⁻¹) • (F * (B * B') * Fᴴ) := by
    intro B B' hB
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show F * B * Fᴴ * (F * B' * Fᴴ) = F * B * (Fᴴ * F) * B' * Fᴴ by simp only [Matrix.mul_assoc], hF,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc F B P, hB, smul_smul]
    congr 1
    · field_simp
    · simp only [Matrix.mul_assoc]
  set K := (F ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) with hK
  have hKK : Kᴴ * K = (ν : ℂ) • ((1 : Matrix D D ℂ) ⊗ₖ (F * Fᴴ)) := by
    have e : Kᴴ * K = ((1 : Matrix D D ℂ) ⊗ₖ F) * cᴴ * ((Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (F ⊗ₖ (1 : Matrix D D ℂ))) * c *
        ((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) := by
      rw [hK, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e, hFF, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ (P ⊗ₖ _), hPc,
      Matrix.mul_assoc _ cᴴ, h1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, hFP]
  have hKK' : K * Kᴴ = (ν : ℂ) • ((F * Fᴴ) ⊗ₖ (1 : Matrix D D ℂ)) := by
    have e : K * Kᴴ = (F ⊗ₖ (1 : Matrix D D ℂ)) * c * (((1 : Matrix D D ℂ) ⊗ₖ Fᴴ) * ((1 : Matrix D D ℂ) ⊗ₖ F)) *
        cᴴ * (Fᴴ ⊗ₖ (1 : Matrix D D ℂ)) := by
      rw [hK, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e, hFF', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (F ⊗ₖ _) c, hcP,
      Matrix.mul_assoc (F ⊗ₖ _) c cᴴ, h2,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hFP]
  refine ⟨?_, ?_, fun a b => ⟨?_, ?_⟩, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · rw [conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKK, smul_smul,
      Matrix.kronecker_smul]
    congr 1
    field_simp
  · rw [conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKK', smul_smul,
      Matrix.smul_kronecker]
    congr 1
    field_simp
  · rw [blk, show ((ν : ℂ)⁻¹) • (F * Fᴴ) = ((ν : ℂ)⁻¹) • (F * 1 * Fᴴ) by rw [Matrix.mul_one], mulBP _ _ (h3 a b).1,
      Matrix.mul_one]
  · rw [blk, show ((ν : ℂ)⁻¹) • (F * Fᴴ) = ((ν : ℂ)⁻¹) • (F * P * Fᴴ) by rw [hFP], mulBP _ _ hP, (h3 a b).2]
  · rw [blk, blk, mulBP _ _ (h3 a x).1, h4 x a b]
    split_ifs
    · rfl
    · simp
  · simp only [blk]
    rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, h5, hFP]
  · simp only [blk]
    rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, h6, hFP]

end SymPlGH.Paper.Section15Steps
