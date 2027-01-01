module

public import SymPlGH.Paper.Section15Lemma1575KoszulGlue

/-!
# The graded product from its matrix coefficients

Regroup two pairs of letters by factor. The sign differs from the ordinary
product exactly on odd coordinates of the two middle letters.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker
set_option autoImplicit false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {A B X AA BB XX : Type} [Fintype AA] [Fintype BB] [Fintype XX]

/-- A coefficient identity on the two middle letters gives the graded glue law. -/
theorem chart_graded_glue_of_coeff (sp : X ≃ A × B) (p₁ : A → ZMod 2) (p₂ : B → ZMod 2)
    (μ₁ : Matrix A AA ℂ) (spl₁ : AA ≃ A × A) (μ₂ : Matrix B BB ℂ) (spl₂ : BB ≃ B × B)
    (μ : Matrix X XX ℂ) (spl : XX ≃ X × X)
    (hμ : ∀ s c d, μ s (spl.symm (c,d)) =
      μ₁ (sp s).1 (spl₁.symm ((sp c).1, (sp d).1)) *
      μ₂ (sp s).2 (spl₂.symm ((sp c).2, (sp d).2)) * zSign (p₂ (sp c).2 * p₁ (sp d).1)) :
    GradedGlue sp p₁ p₂ μ₁ spl₁ μ₂ spl₂ μ spl := by
  let e : AA × BB ≃ XX := (Equiv.prodCongr spl₁ spl₂).trans
    ((Equiv.prodProdProdComm A A B B).trans ((Equiv.prodCongr sp.symm sp.symm).trans spl.symm))
  have he (a : AA) (b : BB) :
      e (a,b) = spl.symm (sp.symm ((spl₁ a).1,(spl₂ b).1), sp.symm ((spl₁ a).2,(spl₂ b).2)) := rfl
  intro c₁ c₂ d₁ d₂
  funext s
  simp only [mulBy, tensV, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [he, hμ, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases zmod2_cases_koszul (p₂ (spl₂ b).1) with hb | hb <;>
    rcases zmod2_cases_koszul (p₁ (spl₁ a).2) with ha | ha <;>
    simp [odV, zSign, ha, hb] <;> ring

end SymPlGH.Paper.Section15Steps
