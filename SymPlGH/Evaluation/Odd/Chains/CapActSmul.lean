module

public import SymPlGH.Evaluation.Odd.Chains.TensorActCable

/-!
# Two right actions through the cap with a scaled product chart (Lemma 15.17)

`Chains.capAct_pair_smul`: for right actions `actF`, `actT` of two strands on `Wᵛ ⊗ 𝟙` through the cap by charts
`c_f`, `c_t`, if the passage `σ` followed by the product of the charts is `c • χ`, then acting by the second strand
after the passage and then by the first is `c` times the action through `χ` (`act_pair_of_cap`, linearity).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C]

/-- **Two right actions through the cap with a scaled product chart** (Lemma 15.17). -/
theorem capAct_pair_smul {W Wv Af At : C} (σ : At ⊗ Af ⟶ Af ⊗ At) (cf : Af ⟶ W ⊗ Wv) (ct : At ⟶ W ⊗ Wv)
    (ev : Wv ⊗ W ⟶ 𝟙_ C) (actF : (Wv ⊗ 𝟙_ C) ⊗ Af ⟶ Wv ⊗ 𝟙_ C) (actT : (Wv ⊗ 𝟙_ C) ⊗ At ⟶ Wv ⊗ 𝟙_ C)
    (hF : actF = ((ρ_ Wv).hom ▷ Af) ≫ ((Wv ◁ cf) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv)
    (hT : actT = ((ρ_ Wv).hom ▷ At) ≫ ((Wv ◁ ct) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv)
    (χ : At ⊗ Af ⟶ W ⊗ Wv) (c : ℂ)
    (hχ : σ ≫ (cf ⊗ₘ ct) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫
      (W ◁ (λ_ Wv).hom)) = c • χ) :
    ((Wv ⊗ 𝟙_ C) ◁ σ) ≫ (α_ (Wv ⊗ 𝟙_ C) Af At).inv ≫ (actF ▷ At) ≫ actT =
      c • (((ρ_ Wv).hom ▷ (At ⊗ Af)) ≫ (Wv ◁ χ) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫
        (ρ_ Wv).inv) := by
  subst hF hT
  rw [act_pair_of_cap σ cf ct ev, hχ, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- **A left action through a cable passage and a scaled right action is the scaled turned action on `Wᵛ`**:
the passage through `Wᵛ ⊗ 𝟙` is that through `Wᵛ` conjugated by the unitor, and the turned action is the passage
followed by the right action through `χ`. -/
theorem turned_of_cable_smul {H Wv W : C} (S : H ⊗ (Wv ⊗ 𝟙_ C) ⟶ Wv ⊗ 𝟙_ C)
    (P₁ : H ⊗ (Wv ⊗ 𝟙_ C) ⟶ (Wv ⊗ 𝟙_ C) ⊗ H) (ρs : (Wv ⊗ 𝟙_ C) ⊗ H ⟶ Wv ⊗ 𝟙_ C) (P : H ⊗ Wv ⟶ Wv ⊗ H)
    (χ : H ⟶ W ⊗ Wv) (f : Wv ⊗ (W ⊗ Wv) ⟶ Wv) (turn : H ⊗ Wv ⟶ Wv) (c : ℂ)
    (hS : S = P₁ ≫ ρs) (hρ : ρs = c • (((ρ_ Wv).hom ▷ H) ≫ (Wv ◁ χ) ≫ f ≫ (ρ_ Wv).inv))
    (hP : P₁ = (H ◁ (ρ_ Wv).hom) ≫ P ≫ ((ρ_ Wv).inv ▷ H)) (hturn : turn = P ≫ ((Wv ◁ χ) ≫ f)) :
    S = c • ((H ◁ (ρ_ Wv).hom) ≫ turn ≫ (ρ_ Wv).inv) := by
  subst hS hρ hP hturn
  rw [Linear.comp_smul]
  congr 1
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]
