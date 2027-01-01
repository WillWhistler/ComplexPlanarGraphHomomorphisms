module

public import SymPlGH.Evaluation.Odd.Chains.BlockActRightLeg
public import SymPlGH.Evaluation.Odd.Structure.BlockChartRead

/-!
# The Frobenius cap of `W Wᵛ` in the one-letter words is the cap of the outer letters after the right action
(Lemmas 15.16 and 15.17)

Lemma 15.16 (the cups and caps of the wire), Lemma 15.17.

For the algebra `E = W Wᵛ` with the evaluation `c⁻¹ ev` and the unit `c coev`, `c` real and nonzero, the Frobenius
cap `m ≫ η†`, read in the one-letter words `(W ⊗ 𝟙)(Wᵛ ⊗ 𝟙)` through the unitors, is the associator, the right
action `RA` of the pair on the letter `Wᵛ` beside `W`, and the cap `coev†` of the outer letters: when `RA` reads as
`dualRightAct ev` between the unitors (`padCap_split`). The scales `c⁻¹` and `c̄` cancel.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The Frobenius cap of `W Wᵛ` in the one-letter words splits** as the right action of the pair on `Wᵛ` beside
`W` followed by the cap of the outer letters (Lemmas 15.16 and 15.17). -/
theorem padCap_split {W Wd : C} (ev : Wd ⊗ W ⟶ 𝟙_ C) (coev : 𝟙_ C ⟶ W ⊗ Wd) {c : ℂ} (hc : c ≠ 0)
    (hr : (starRingEnd ℂ) c = c) (RA : (Wd ⊗ 𝟙_ C) ⊗ ((W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C)) ⟶ Wd ⊗ 𝟙_ C)
    (hRA : ((Wd ⊗ 𝟙_ C) ◁ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫ RA =
      ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ dualRightAct ev ≫ (ρ_ Wd).inv)
    (cap : W ⊗ Wd ⟶ 𝟙_ C) (hcap : cap = d.adjoint coev) :
    (d.adjoint ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ⊗ₘ d.adjoint ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫
        EndAlgebra.mul (⟨W, Wd, c⁻¹ • ev, c • coev⟩ : EndAlgebra d) ≫ d.adjoint (c • coev) =
      ((α_ (W ⊗ 𝟙_ C) (Wd ⊗ 𝟙_ C) ((W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C))).hom ≫ ((W ⊗ 𝟙_ C) ◁ RA)) ≫
        (d.adjoint ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ≫ cap) := by
  subst hcap
  have hρ : ∀ Z : C, d.adjoint (ρ_ Z).inv = (ρ_ Z).hom := fun Z => by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hPa : d.adjoint ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) = (ρ_ W).hom ⊗ₘ (ρ_ Wd).hom := by
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hρ, hρ,
      MonoidalCategory.tensorHom_def']
  have hPP : ((ρ_ W).hom ⊗ₘ (ρ_ Wd).hom) ≫ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id]
  have hRA' : RA = ((Wd ⊗ 𝟙_ C) ◁ ((ρ_ W).hom ⊗ₘ (ρ_ Wd).hom)) ≫ ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ dualRightAct ev ≫
      (ρ_ Wd).inv := by
    rw [← hRA, ← MonoidalCategory.whiskerLeft_comp_assoc, hPP, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hRA', hPa]
  simp only [EndAlgebra.mul, dualRightAct, map_smulₛₗ, hr, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  monoidal

end SymPlGH.Evaluation.Odd.Structure
