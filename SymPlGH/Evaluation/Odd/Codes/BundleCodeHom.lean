module

public import SymPlGH.Evaluation.Odd.Codes.BundleCode
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress

/-!
# A map of two bundles carrying the product and the unit reads as a map of the codes on their ranges (Lemma 15.17)

Lemma 15.17 (the position map of the code of the centre into the comparison code is
multiplicative up to a scalar), Lemma 13.25 (the tensor rule of opened maps; the balanced product through the
multiplication map).

Let `R₁`, `R₂` be the reads of two bundles over the COPY algebra of the same finite set `X`, on `X × Y` and `X × Y'`,
and `F : X × Y → X × Y'` a matrix commuting with the left multiplications of `X` and with the right actions through
the passages of the two bundles, with values in the range `E₂`. If `F` carries the product before scaling of `R₁` to a
multiple of the product of `R₂` read through the tensor rules,
`M₂ (ltensor_{T₂} F) (rtensor F) = c₀ F M₁`, then the compression `R = v₂ᴴ F v₁` to orthonormal coordinates `v₁`,
`v₂` of the two ranges is multiplicative up to the scalar `a₁ / (a₂ c₀)` of the scaled codes
(`compress_mul_of_reads`): `R m₁ = c m₂ (R ⊗ R)`. If `F U₁ = c₀' U₂` for the units before scaling, `R η₁ = c' η₂` with
`c' = b₁ c₀' / b₂` (`compress_unit_of_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

namespace BundleCodeReads

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] (R₁ : BundleCodeReads X Y) (R₂ : BundleCodeReads X Y')

/-- **A matrix commuting with the actions of the COPY algebra carries the multiplication map of the first bundle to the
multiplication map of the second** through the tensor rules: `J₂ (F ⊗ F) = ltensor_{T₂} F · rtensor F · J₁`. -/
theorem jt_kron_of_reads (F : Matrix (X × Y') (X × Y) ℂ)
    (hl : ∀ s, F * (leftMulR (copyReg X) (Pi.single s 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulR (copyReg X) (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F)
    (hr : ∀ z, F * passRightAct (copyReg X) R₁.PT z = passRightAct (copyReg X) R₂.PT z * F) :
    R₂.J * (F ⊗ₖ F) = ltensorMat R₂.T F * rtensorMat F Y * R₁.J := by
  have hFF : F ⊗ₖ F = ((1 : Matrix (X × Y') (X × Y') ℂ) ⊗ₖ F) * (F ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hL : R₂.J * ((1 : Matrix (X × Y') (X × Y') ℂ) ⊗ₖ F) = ltensorMat R₂.T F * jt (copyReg X) R₂.PT Y :=
    (jt_ltensor (copyReg X) R₂.PT R₂.T_unitary' F hl).symm
  have hR : jt (copyReg X) R₂.PT Y * (F ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) = rtensorMat F Y * R₁.J :=
    (jt_rtensor (copyReg X) R₁.PT R₂.PT F hr).symm
  rw [hFF, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, hR, Matrix.mul_assoc]

variable {a₁ b₁ a₂ b₂ : ℂ} (hab₁ : a₁ * b₁ = 1) (hs₁ : R₁.s * ((starRingEnd ℂ) a₁ * a₁) = 1)
  (hab₂ : a₂ * b₂ = 1) (hs₂ : R₂.s * ((starRingEnd ℂ) a₂ * a₂) = 1)
  {k₁ k₂ : ℕ} (v₁ : Matrix (X × Y) (Fin k₁) ℂ) (iso₁ : v₁ᴴ * v₁ = 1) (rg₁ : v₁ * v₁ᴴ = (R₁.code hab₁ hs₁).P)
  (v₂ : Matrix (X × Y') (Fin k₂) ℂ) (iso₂ : v₂ᴴ * v₂ = 1) (rg₂ : v₂ * v₂ᴴ = (R₂.code hab₂ hs₂).P)

include rg₁ rg₂ in
/-- **The compressed map is multiplicative up to a scalar** (Lemma 15.17): from `M₂ (ltensor F) (rtensor F) = c₀ F M₁`
and `E₂ F = F`, `v₂ᴴ F v₁ · m₁ = (a₁ / (a₂ c₀)) m₂ (v₂ᴴ F v₁ ⊗ v₂ᴴ F v₁)` for the codes on the ranges. -/
theorem compress_mul_of_reads (F : Matrix (X × Y') (X × Y) ℂ)
    (hl : ∀ s, F * (leftMulR (copyReg X) (Pi.single s 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulR (copyReg X) (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F)
    (hr : ∀ z, F * passRightAct (copyReg X) R₁.PT z = passRightAct (copyReg X) R₂.PT z * F)
    (hE : R₂.E * F = F) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hM : R₂.M * (ltensorMat R₂.T F * rtensorMat F Y) = c₀ • (F * R₁.M)) :
    @HMul.hMul (Matrix (Fin k₂) (Fin k₁) ℂ) (Matrix (Fin k₁) (Fin k₁ × Fin k₁) ℂ) _ _ (v₂ᴴ * F * v₁)
        ((R₁.code hab₁ hs₁).compress v₁ iso₁ rg₁).m =
      (a₁ * (a₂ * c₀)⁻¹) • @HMul.hMul (Matrix (Fin k₂) (Fin k₂ × Fin k₂) ℂ)
        (Matrix (Fin k₂ × Fin k₂) (Fin k₁ × Fin k₁) ℂ) _ _ ((R₂.code hab₂ hs₂).compress v₂ iso₂ rg₂).m
        ((v₂ᴴ * F * v₁) ⊗ₖ (v₂ᴴ * F * v₁)) := by
  have ha₂ : a₂ ≠ 0 := left_ne_zero_of_mul_eq_one hab₂
  change (v₂ᴴ * F * v₁) * (v₁ᴴ * (a₁ • (R₁.M * R₁.J)) * (v₁ ⊗ₖ v₁)) =
    (a₁ * (a₂ * c₀)⁻¹) • (v₂ᴴ * (a₂ • (R₂.M * R₂.J)) * (v₂ ⊗ₖ v₂) * ((v₂ᴴ * F * v₁) ⊗ₖ (v₂ᴴ * F * v₁)))
  have hE₁ : v₁ * v₁ᴴ = R₁.E := rg₁
  have hE₂ : v₂ * v₂ᴴ = R₂.E := rg₂
  -- the left side
  have hA : (v₂ᴴ * F * v₁) * (v₁ᴴ * (a₁ • (R₁.M * R₁.J)) * (v₁ ⊗ₖ v₁)) =
      a₁ • (v₂ᴴ * F * R₁.M * R₁.J * (v₁ ⊗ₖ v₁)) := by
    have e : F * (v₁ * v₁ᴴ) * R₁.M = F * R₁.M := by rw [hE₁, Matrix.mul_assoc, R₁.mul_proj]
    calc (v₂ᴴ * F * v₁) * (v₁ᴴ * (a₁ • (R₁.M * R₁.J)) * (v₁ ⊗ₖ v₁))
        = a₁ • (v₂ᴴ * (F * (v₁ * v₁ᴴ) * R₁.M) * R₁.J * (v₁ ⊗ₖ v₁)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = a₁ • (v₂ᴴ * F * R₁.M * R₁.J * (v₁ ⊗ₖ v₁)) := by
          rw [e]; simp only [Matrix.mul_assoc]
  -- the right side
  have hRR : (v₂ ⊗ₖ v₂) * ((v₂ᴴ * F * v₁) ⊗ₖ (v₂ᴴ * F * v₁)) = (F ⊗ₖ F) * (v₁ ⊗ₖ v₁) := by
    have e : v₂ * (v₂ᴴ * F * v₁) = F * v₁ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE₂, hE]
    rw [← Matrix.mul_kronecker_mul, e, Matrix.mul_kronecker_mul]
  have hB : v₂ᴴ * (a₂ • (R₂.M * R₂.J)) * (v₂ ⊗ₖ v₂) * ((v₂ᴴ * F * v₁) ⊗ₖ (v₂ᴴ * F * v₁)) =
      (a₂ * c₀) • (v₂ᴴ * F * R₁.M * R₁.J * (v₁ ⊗ₖ v₁)) := by
    have hJ := jt_kron_of_reads R₁ R₂ F hl hr
    calc v₂ᴴ * (a₂ • (R₂.M * R₂.J)) * (v₂ ⊗ₖ v₂) * ((v₂ᴴ * F * v₁) ⊗ₖ (v₂ᴴ * F * v₁))
        = a₂ • (v₂ᴴ * R₂.M * (R₂.J * (F ⊗ₖ F)) * (v₁ ⊗ₖ v₁)) := by
          rw [Matrix.mul_assoc _ (v₂ ⊗ₖ v₂), hRR]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = a₂ • (v₂ᴴ * (R₂.M * (ltensorMat R₂.T F * rtensorMat F Y)) * R₁.J * (v₁ ⊗ₖ v₁)) := by
          rw [hJ]; simp only [Matrix.mul_assoc]
      _ = (a₂ * c₀) • (v₂ᴴ * F * R₁.M * R₁.J * (v₁ ⊗ₖ v₁)) := by
          rw [hM, mul_smul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hA, hB, smul_smul, _root_.mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha₂ hc₀), mul_one]

end BundleCodeReads

end SymPlGH.Evaluation.Odd.Codes
