module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostChart
public import SymPlGH.Paper.Section15StepsStringPassagesProofStep

/-!
# Section 15.11, Lemma 15.42 (8a): passing a contraction read through two carried passages

Two wires `𝒴₁`, `𝒴₂` are passed by passages carried across maps `Θ₁ : 𝒳₁ → 𝒴₁`, `Θ₂ : 𝒳₂ → 𝒴₂`
(`c_{𝒴ᵢ} = κᵢ⁻¹ (Θᵢ ⊗ 1) c_{𝒳ᵢ} (1 ⊗ Θᵢ^*)`, `Θᵢ Θᵢ^* = κᵢ Qᵢ`), and a map `Θ₃ : 𝒳₃ → 𝒴₃` commutes with the
passages. A map `ε : 𝒴₁ ⊗ 𝒴₂ → 𝒴₃` cut by `Q₁ ⊗ Q₂` with `ε (Θ₁ ⊗ Θ₂) = Θ₃ μ` for a map `μ : 𝒳₁ ⊗ 𝒳₂ → 𝒳₃`
that the passages pass is passed by the passages: the proof of (8a), the two maps `Θ` on the left being onto.

* `passesHostMap_of_contraction`: the reduction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {D X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type} [Fintype D] [DecidableEq D] [Fintype X₁] [DecidableEq X₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃] [DecidableEq Y₃]

/-- **The reduction of (8a)**: a contraction `ε` cut by `Q₁ ⊗ Q₂`, read through the two carried passages as
`ε (Θ₁ ⊗ Θ₂) = Θ₃ μ` with `μ` passed by the passages and `Θ₃` commuting with them, is passed by the passages. -/
theorem passesHostMap_of_contraction {κ₁ κ₂ : ℂ} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    {Θ₁ : Matrix Y₁ X₁ ℂ} {Θ₂ : Matrix Y₂ X₂ ℂ} {Θ₃ : Matrix Y₃ X₃ ℂ} {Q₁ : Matrix Y₁ Y₁ ℂ} {Q₂ : Matrix Y₂ Y₂ ℂ}
    (h₁ : Θ₁ * Θ₁ᴴ = κ₁ • Q₁) (h₂ : Θ₂ * Θ₂ᴴ = κ₂ • Q₂)
    {cX₁ : Matrix (X₁ × D) (D × X₁) ℂ} {cX₂ : Matrix (X₂ × D) (D × X₂) ℂ} {cX₃ : Matrix (X₃ × D) (D × X₃) ℂ}
    {cY₃ : Matrix (Y₃ × D) (D × Y₃) ℂ} (hΘ₃ : CommutesPass cX₃ cY₃ Θ₃)
    {ε : Matrix Y₃ (Y₁ × Y₂) ℂ} (hεQ : ε * (Q₁ ⊗ₖ Q₂) = ε) {μ : Matrix X₃ (X₁ × X₂) ℂ}
    (hid : ε * (Θ₁ ⊗ₖ Θ₂) = Θ₃ * μ) (hμ : CommutesPass (successiveCarrierPassage cX₁ cX₂) cX₃ μ) :
    PassesHostMap (thetaPass κ₁ Θ₁ cX₁) (thetaPass κ₂ Θ₂ cX₂) cY₃ ε := by
  rw [passesHostMap_iff_commutesPass, commutesPass_iff_block]
  rw [commutesPass_iff_block] at hΘ₃ hμ
  intro a b
  have hsplit : passageBlock (successiveCarrierPassage (thetaPass κ₁ Θ₁ cX₁) (thetaPass κ₂ Θ₂ cX₂)) a b =
      (κ₁⁻¹ * κ₂⁻¹) • ((Θ₁ ⊗ₖ Θ₂) * passageBlock (successiveCarrierPassage cX₁ cX₂) a b * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ)) := by
    rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [passageBlock_thetaPass, passageBlock_thetaPass, smul_kronecker, kronecker_smul, smul_smul,
      mul_kronecker_mul, mul_kronecker_mul]
  have hQ : ε * ((Θ₁ ⊗ₖ Θ₂) * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ)) = (κ₁ * κ₂) • ε := by
    rw [← mul_kronecker_mul, h₁, h₂, smul_kronecker, kronecker_smul, smul_smul, Matrix.mul_smul, hεQ]
  rw [hsplit, Matrix.mul_smul]
  calc passageBlock cY₃ a b * ε = (κ₁⁻¹ * κ₂⁻¹) • (passageBlock cY₃ a b * ((κ₁ * κ₂) • ε)) := by
        rw [Matrix.mul_smul, smul_smul, show κ₁⁻¹ * κ₂⁻¹ * (κ₁ * κ₂) = 1 by field_simp, one_smul]
    _ = (κ₁⁻¹ * κ₂⁻¹) • (passageBlock cY₃ a b * Θ₃ * μ * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ)) := by
        rw [← hQ, ← Matrix.mul_assoc ε, hid]; simp only [Matrix.mul_assoc]
    _ = (κ₁⁻¹ * κ₂⁻¹) • (Θ₃ * (μ * passageBlock (successiveCarrierPassage cX₁ cX₂) a b) * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ)) := by
        rw [hΘ₃, Matrix.mul_assoc Θ₃, hμ]
    _ = (κ₁⁻¹ * κ₂⁻¹) • (ε * ((Θ₁ ⊗ₖ Θ₂) * passageBlock (successiveCarrierPassage cX₁ cX₂) a b * (Θ₁ᴴ ⊗ₖ Θ₂ᴴ))) := by
        rw [← Matrix.mul_assoc Θ₃, ← hid]; simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps.Corner
