module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Fine.OpenedCompression

/-!
# Bimodule matrices are closed under the two tensor rules (Section 21)

Lemma 13.25 (the tensor rule: for `f ⊗ f'` on `YZ` split by `δ`, the second
branch is moved past `F(Y)` by `χ_Y`, and the two completions are applied in parallel), Lemma 13.19.

A matrix `g` on `K ⊗ Y` commuting with the left multiplications and the right actions of the reference
(`OpenedCarrierData.IsBimMat`) gives such matrices on the tensor carriers: `g ⊗ 1_Z`
(`isBimMat_rtensor`) and `g` carried past `Z` by the passage (`isBimMat_ltensor`). Both follow from the
naturality of the multiplication map `J` (`jt_rtensor`, `jt_ltensor`, `jMat_left`, `jMat_right`) and
the cancellation of `J`, a coisometry (`jMat_coisometry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

/-- Matrices agreeing after the tensor comparison `jMat` are equal. -/
theorem cancel_jMat (D₁ D₂ : OpenedCarrierData laws std hV hp) {Z : Type}
    {A B : Matrix Z (X × (D₁.Y × D₂.Y)) ℂ} (h : A * jMat D₁ D₂ = B * jMat D₁ D₂) : A = B := by
  have e := congrArg (· * (jMat D₁ D₂)ᴴ) h
  simp only [Matrix.mul_assoc, jMat_coisometry, Matrix.mul_one] at e
  exact e

variable (D₁ D₁' D₂ D₂' : OpenedCarrierData laws std hV hp)

/-- **`g ⊗ 1` is a bimodule matrix of the tensor carriers.** -/
theorem isBimMat_rtensor (c₃ hc passMul pass) (c₃' hc' passMul' pass')
    {g : Matrix (X × D₁'.Y) (X × D₁.Y) ℂ} (hg : IsBimMat D₁ D₁' g) :
    IsBimMat (tensor D₁ D₂ c₃ hc passMul pass) (tensor D₁' D₂ c₃' hc' passMul' pass')
      (rtensorMat g D₂.Y) := by
  have hJ : rtensorMat g D₂.Y * jMat D₁ D₂ = jMat D₁' D₂ * (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) :=
    jt_rtensor (Z := D₂.Y) (refRegAlgebra laws) D₁.recPass D₁'.recPass g (passRight_comm_of hg.2)
  refine ⟨fun A hA => ?_, fun T _ => ?_⟩
  · apply cancel_jMat D₁ D₂
    have k : (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
        ((A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) =
        ((A ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
          (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hg.1 A hA, Matrix.one_mul]
    calc rtensorMat g D₂.Y * (A ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂
        = rtensorMat g D₂.Y * jMat D₁ D₂ *
            ((A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
          rw [Matrix.mul_assoc, ← jMat_left D₁ D₂ hA, Matrix.mul_assoc]
      _ = jMat D₁' D₂ * ((A ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
            (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
          rw [hJ, Matrix.mul_assoc, k, Matrix.mul_assoc]
      _ = (A ⊗ₖ (1 : Matrix (D₁'.Y × D₂.Y) (D₁'.Y × D₂.Y) ℂ)) * rtensorMat g D₂.Y * jMat D₁ D₂ := by
          rw [jMat_left D₁' D₂ hA, Matrix.mul_assoc, ← hJ, Matrix.mul_assoc]
  · apply cancel_jMat D₁ D₂
    have r₁ := jMat_right D₁ D₂ T
    have r₂ := jMat_right D₁' D₂ T
    rw [← hc] at r₁
    rw [← hc'] at r₂
    have k : (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
        ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) =
        ((1 : Matrix (X × D₁'.Y) (X × D₁'.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) *
          (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    calc rtensorMat g D₂.Y * openedRight m η c₃ T * jMat D₁ D₂
        = rtensorMat g D₂.Y * jMat D₁ D₂ *
            ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) := by
          rw [Matrix.mul_assoc, ← r₁, Matrix.mul_assoc]
      _ = jMat D₁' D₂ * ((1 : Matrix (X × D₁'.Y) (X × D₁'.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) *
            (g ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
          rw [hJ, Matrix.mul_assoc, k, Matrix.mul_assoc]
      _ = openedRight m η c₃' T * rtensorMat g D₂.Y * jMat D₁ D₂ := by
          rw [r₂, Matrix.mul_assoc, ← hJ, Matrix.mul_assoc]

/-- **`g` carried past `Z` by the passage is a bimodule matrix of the tensor carriers.** -/
theorem isBimMat_ltensor (c₃ hc passMul pass) (c₃' hc' passMul' pass')
    {g : Matrix (X × D₂'.Y) (X × D₂.Y) ℂ} (hg : IsBimMat D₂ D₂' g) :
    IsBimMat (tensor D₁ D₂ c₃ hc passMul pass) (tensor D₁ D₂' c₃' hc' passMul' pass')
      (ltensorMat D₁.c g) := by
  have hJ : ltensorMat D₁.c g * jMat D₁ D₂ =
      jMat D₁ D₂' * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) :=
    jt_ltensor (Y := D₂.Y) (Y' := D₂'.Y) (refRegAlgebra laws) D₁.recPass D₁.cu g (leftMul_comm_of hg.1)
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · apply cancel_jMat D₁ D₂
    have k : ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) *
        ((A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) =
        ((A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂'.Y) (X × D₂'.Y) ℂ)) *
          ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    calc ltensorMat D₁.c g * (A ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂
        = ltensorMat D₁.c g * jMat D₁ D₂ *
            ((A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
          rw [Matrix.mul_assoc, ← jMat_left D₁ D₂ hA, Matrix.mul_assoc]
      _ = jMat D₁ D₂' * ((A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂'.Y) (X × D₂'.Y) ℂ)) *
            ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) := by
          rw [hJ, Matrix.mul_assoc, k, Matrix.mul_assoc]
      _ = (A ⊗ₖ (1 : Matrix (D₁.Y × D₂'.Y) (D₁.Y × D₂'.Y) ℂ)) * ltensorMat D₁.c g * jMat D₁ D₂ := by
          rw [jMat_left D₁ D₂' hA, Matrix.mul_assoc, ← hJ, Matrix.mul_assoc]
  · apply cancel_jMat D₁ D₂
    have r₁ := jMat_right D₁ D₂ T
    have r₂ := jMat_right D₁ D₂' T
    rw [← hc] at r₁
    rw [← hc'] at r₂
    have k : ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) *
        ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) =
        ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂'.c T) *
          ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hg.2 T hT]
    calc ltensorMat D₁.c g * openedRight m η c₃ T * jMat D₁ D₂
        = ltensorMat D₁.c g * jMat D₁ D₂ *
            ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) := by
          rw [Matrix.mul_assoc, ← r₁, Matrix.mul_assoc]
      _ = jMat D₁ D₂' * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂'.c T) *
            ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ g) := by
          rw [hJ, Matrix.mul_assoc, k, Matrix.mul_assoc]
      _ = openedRight m η c₃' T * ltensorMat D₁.c g * jMat D₁ D₂ := by
          rw [r₂, Matrix.mul_assoc, ← hJ, Matrix.mul_assoc]

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine
