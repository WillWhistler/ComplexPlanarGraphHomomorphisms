module

public import SymPlGH.Literature.CompactOpeningRightCurlCorner

/-! # A natural dagger right curl makes right mates preserve self-adjointness -/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {X D : C}

private def bendCurlCap [ExactPairing X D] (cap : D ⊗ X ⟶ 𝟙_ C) : X ⟶ X :=
  tensorLeftHomEquiv X X D (𝟙_ C) cap ≫ (ρ_ X).hom

private theorem rightCurlCap_bend [ExactPairing X D] (cap : X ⊗ D ⟶ 𝟙_ C) :
    rightTensorCurl (η_ X D) cap (β_ X X).hom = bendCurlCap ((β_ X D).inv ≫ cap) := by
  have cross : (α_ X X D).inv ≫ (β_ X X).hom ▷ D ≫ (α_ X X D).hom =
      (β_ X (X ⊗ D)).hom ≫ (α_ X D X).hom ≫ X ◁ (β_ X D).inv := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
  calc
    _ = (ρ_ X).inv ≫ X ◁ (η_ X D) ≫ (β_ X (X ⊗ D)).hom ≫ (α_ X D X).hom ≫
        X ◁ (β_ X D).inv ≫ X ◁ cap ≫ (ρ_ X).hom := by
      simp only [rightTensorCurl, ← reassoc_of% cross]
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc,
        ← whiskerLeft_comp_assoc]
      simp only [bendCurlCap, tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc]

omit [BraidedCategory C] in
private theorem bendCurlCap_pre [ExactPairing X D] (cap : D ⊗ X ⟶ 𝟙_ C) (f : X ⟶ X) :
    bendCurlCap (D ◁ f ≫ cap) = f ≫ bendCurlCap cap := by
  simp only [bendCurlCap, ← Category.assoc f]
  congr 1
  apply (tensorLeftHomEquiv X X D (𝟙_ C)).symm.injective
  rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]

omit [BraidedCategory C] in
private theorem bendCurlCap_post [HasRightDual X] (cap : Xᘁ ⊗ X ⟶ 𝟙_ C) (f : X ⟶ X) :
    bendCurlCap ((fᘁ) ▷ X ≫ cap) = bendCurlCap cap ≫ f := by
  simp only [bendCurlCap, tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc, whiskerLeft_comp]
  rw [← rightUnitor_naturality f, whisker_exchange_assoc f cap,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← coevaluation_comp_rightAdjointMate f, comp_whiskerRight,
    Category.assoc, associator_naturality_middle_assoc]

/-- Commutation with an ordinary right curl forces the matching mixed-cap mate slide. -/
theorem rightCurl_cap_mate_of_natural [HasRightDual X] (cap : X ⊗ Xᘁ ⟶ 𝟙_ C) (f : X ⟶ X)
    (natural : f ≫ rightTensorCurl (η_ X (Xᘁ)) cap (β_ X X).hom =
      rightTensorCurl (η_ X (Xᘁ)) cap (β_ X X).hom ≫ f) :
    f ▷ (Xᘁ) ≫ cap = X ◁ (fᘁ) ≫ cap := by
  let k := (β_ X (Xᘁ)).inv ≫ cap
  have c : f ≫ bendCurlCap k = bendCurlCap k ≫ f := by
    rw [← rightCurlCap_bend cap]
    exact natural
  have bent := (bendCurlCap_pre k f).trans (c.trans (bendCurlCap_post k f).symm)
  have slide : (Xᘁ) ◁ f ≫ k = (fᘁ) ▷ X ≫ k := by
    apply (tensorLeftHomEquiv X X (Xᘁ) (𝟙_ C)).injective
    apply (cancel_mono (ρ_ X).hom).1
    exact bent
  apply (cancel_epi (β_ X (Xᘁ)).inv).1
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
    ← BraidedCategory.braiding_inv_naturality_left_assoc]
  exact slide

variable [Preadditive C] [Linear ℂ C]

/-- When the cap is the adjoint of the actual right cup, commutation with its
curl makes the right mate of a self-adjoint arrow self-adjoint. -/
theorem starMate_of_rightCurl_natural [HasRightDual X] (d : MonoidalDagger C) (f : X ⟶ X)
    (self : d.adjoint f = f)
    (natural : f ≫ rightTensorCurl (η_ X (Xᘁ)) (d.adjoint (η_ X (Xᘁ))) (β_ X X).hom =
      rightTensorCurl (η_ X (Xᘁ)) (d.adjoint (η_ X (Xᘁ))) (β_ X X).hom ≫ f) :
    d.adjoint (fᘁ) = fᘁ := by
  let cup := η_ X (Xᘁ)
  let cap := d.adjoint cup
  have cupSlide : cup ≫ X ◁ (fᘁ) = cup ≫ f ▷ (Xᘁ) := coevaluation_comp_rightAdjointMate f
  have capSlide := rightCurl_cap_mate_of_natural cap f natural
  have read : X ◁ d.adjoint (fᘁ) ≫ cap = f ▷ (Xᘁ) ≫ cap := by
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, self] using
      congrArg (fun g : 𝟙_ C ⟶ X ⊗ Xᘁ => d.adjoint g) cupSlide
  have cupEq : cup ≫ X ◁ (fᘁ) = cup ≫ X ◁ d.adjoint (fᘁ) := by
    simpa only [cap, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint] using
      congrArg (fun g : X ⊗ Xᘁ ⟶ 𝟙_ C => d.adjoint g) (read.trans capSlide)
  have bent := congrArg (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ) (Xᘁ)).symm cupEq
  apply (cancel_epi (ρ_ (Xᘁ)).hom).1
  simpa only [cup, tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using bent.symm

end SymPlGH.CompactOpening
