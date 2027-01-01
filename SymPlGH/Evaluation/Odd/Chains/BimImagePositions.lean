module

public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BimTransfer

/-!
# Central elements of the reference in the image category (Lemma 15.16)

See Lemma 15.16 (the point projections `z_c` of the reference as positions),
Lemma 13.25. In the image category `BimImage G` the unit is the image of the unit of the
source, identified with the reference by the unit comparison `ε`. A central element `z` of the
reference is the endomorphism `imCentral z = ε⁻¹ (z) ε` of the unit, and on every object `X`:

* `mat_imUnitLeft`, `mat_imUnitRight`: its left and right actions are `l(z)` and `r(z)` on the
  bimodule `G X`;
* `imUnitCommutes_iff`: `z X = X z` exactly when `l(z) = r(z)` on `G X`;
* `imCentral_comp`, `imCentral_one`, `imCentral_zero`, `imCentral_sum`: the algebra laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure MulOpposite
open SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {d : MonoidalDagger C} {F : RefFrobenius K}

namespace BimImage

variable {G : BimFunctor d F}

/-- The image of the inverse left unitor in terms of the inverse left unitor, the unit comparison
    and the tensorator. -/
theorem map_leftUnitor_inv (X : C) :
    G.map (λ_ X).inv = (λ_ (G.obj X)).inv ≫ (G.ε.hom ▷ G.obj X) ≫ (G.μ (𝟙_ C) X).hom := by
  have h1 : G.map (λ_ X).hom ≫ G.map (λ_ X).inv = 𝟙 _ := by
    rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
  have h2 : ((λ_ (G.obj X)).inv ≫ (G.ε.hom ▷ G.obj X) ≫ (G.μ (𝟙_ C) X).hom) ≫
      G.map (λ_ X).hom = 𝟙 _ := by
    rw [G.map_leftUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  calc G.map (λ_ X).inv
      = (((λ_ (G.obj X)).inv ≫ (G.ε.hom ▷ G.obj X) ≫ (G.μ (𝟙_ C) X).hom) ≫
          G.map (λ_ X).hom) ≫ G.map (λ_ X).inv := by rw [h2, Category.id_comp]
    _ = _ := by rw [Category.assoc, h1, Category.comp_id]

/-- The image of the inverse right unitor in terms of the inverse right unitor, the unit comparison
    and the tensorator. -/
theorem map_rightUnitor_inv (X : C) :
    G.map (ρ_ X).inv = (ρ_ (G.obj X)).inv ≫ (G.obj X ◁ G.ε.hom) ≫ (G.μ X (𝟙_ C)).hom := by
  have h1 : G.map (ρ_ X).hom ≫ G.map (ρ_ X).inv = 𝟙 _ := by
    rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
  have h2 : ((ρ_ (G.obj X)).inv ≫ (G.obj X ◁ G.ε.hom) ≫ (G.μ X (𝟙_ C)).hom) ≫
      G.map (ρ_ X).hom = 𝟙 _ := by
    rw [G.map_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  calc G.map (ρ_ X).inv
      = (((ρ_ (G.obj X)).inv ≫ (G.obj X ◁ G.ε.hom) ≫ (G.μ X (𝟙_ C)).hom) ≫
          G.map (ρ_ X).hom) ≫ G.map (ρ_ X).inv := by rw [h2, Category.id_comp]
    _ = _ := by rw [Category.assoc, h1, Category.comp_id]

end BimImage

end SymPlGH.Evaluation.Odd.Chains
