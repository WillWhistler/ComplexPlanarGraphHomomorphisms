module

public import SymPlGH.Decision.Spaces.Graded.GRule

/-!
# Wrapping a map by a strand

Section 44 (adding the same prefix to both words wraps the vector with its cup) and Lemma 44.1 (a step
inside a longer string). For a strand `P` and a map `h : X → Z Y` producing a presented object `Z` to the left of the
rest `Y`, the wrap `P h → F_P(Z) (P Y)` applies `h` after `P` and slides `Z` to the left of `P` (`wrapO`). It is
natural in `X`, `Y` and `Z` (`wrapO_post`, `wrapO_obj`), wrapping by a product strand is wrapping twice
(`wrapO_prod`), and wrapping a composite of two maps producing `Z₀` and then `Z₁` is the composite of the wraps up
to the insertion of the second cup between `F(Z₀)` and `F(Z₁)` (`wrapO_comp`). The step of a rule is the wrap of the
rule (`RuleD.stepS_eq_wrapO`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {τ : Type} {L : τ → C} {T : WordCat L d}

open PObj

namespace GStrand

variable (P : GStrand T)

/-- **The wrap of a map by a strand.** -/
def wrapO {X Y : C} (Z : C) (h : X ⟶ Z ⊗ Y) : P.V ⊗ X ⟶ (P.V ⊗ (Z ⊗ P.Vb)) ⊗ (P.V ⊗ Y) :=
  P.V ◁ h ≫ (α_ _ _ _).inv ≫ P.slide Z ▷ Y ≫ (α_ _ _ _).hom

/-- Wrapping commutes with precomposition. -/
theorem wrapO_pre {X' X Y : C} (Z : C) (e : X' ⟶ X) (h : X ⟶ Z ⊗ Y) :
    P.wrapO Z (e ≫ h) = P.V ◁ e ≫ P.wrapO Z h := by
  unfold wrapO; simp only [whiskerLeft_comp, Category.assoc]

/-- Wrapping commutes with postcomposition on the second factor. -/
theorem wrapO_post {X Y Y' : C} (Z : C) (h : X ⟶ Z ⊗ Y) (e : Y ⟶ Y') :
    P.wrapO Z (h ≫ Z ◁ e) = P.wrapO Z h ≫ (P.V ⊗ (Z ⊗ P.Vb)) ◁ (P.V ◁ e) := by
  unfold wrapO
  have h1 : P.V ◁ (h ≫ Z ◁ e) ≫ (α_ _ _ _).inv ≫ P.slide Z ▷ Y' ≫ (α_ _ _ _).hom =
      P.V ◁ h ≫ (α_ _ _ _).inv ≫ ((P.V ⊗ Z) ◁ e ≫ P.slide Z ▷ Y') ≫ (α_ _ _ _).hom := by
    simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
  rw [h1, whisker_exchange]
  simp only [Category.assoc, associator_naturality_right]

/-- Wrapping commutes with pre- and postcomposition. -/
theorem wrapO_pre_post {X' X Y Y' : C} (Z : C) (e₁ : X' ⟶ X) (h : X ⟶ Z ⊗ Y) (e₂ : Y ⟶ Y') :
    P.wrapO Z (e₁ ≫ h ≫ Z ◁ e₂) = P.V ◁ e₁ ≫ P.wrapO Z h ≫ (P.V ⊗ (Z ⊗ P.Vb)) ◁ (P.V ◁ e₂) := by
  rw [wrapO_pre, wrapO_post]

/-- The slide of a strand is natural. -/
theorem slide_natural {Z Z' : C} (k : Z ⟶ Z') :
    P.V ◁ k ≫ P.slide Z' = P.slide Z ≫ (P.V ◁ (k ▷ P.Vb)) ▷ P.V := by
  unfold slide
  have h1 : P.V ◁ k ≫ (ρ_ _).inv ≫ (P.V ⊗ Z') ◁ d.adjoint P.ev ≫ (α_ _ _ _).hom ≫
      P.V ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv =
      (ρ_ _).inv ≫ ((P.V ◁ k) ▷ 𝟙_ C ≫ (P.V ⊗ Z') ◁ d.adjoint P.ev) ≫ (α_ _ _ _).hom ≫
        P.V ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
    simp only [Category.assoc, rightUnitor_inv_naturality_assoc]
  rw [h1, ← whisker_exchange]
  monoidal

/-- Wrapping commutes with a map on the first factor. -/
theorem wrapO_obj {X Y Z Z' : C} (h : X ⟶ Z ⊗ Y) (k : Z ⟶ Z') :
    P.wrapO Z' (h ≫ k ▷ Y) = P.wrapO Z h ≫ (P.V ◁ (k ▷ P.Vb)) ▷ (P.V ⊗ Y) := by
  unfold wrapO
  have h1 : P.V ◁ (h ≫ k ▷ Y) ≫ (α_ _ _ _).inv ≫ P.slide Z' ▷ Y ≫ (α_ _ _ _).hom =
      P.V ◁ h ≫ (α_ _ _ _).inv ≫ (P.V ◁ k ≫ P.slide Z') ▷ Y ≫ (α_ _ _ _).hom := by
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_middle_assoc]
  rw [h1, slide_natural]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left]

/-- **Wrapping a composite** inserts the second cup between the two produced wraps. -/
theorem wrapO_comp {X Y₀ Y₁ Z₀ Z₁ : C} (h₀ : X ⟶ Z₀ ⊗ Y₀) (h₁ : Y₀ ⟶ Z₁ ⊗ Y₁) :
    P.wrapO (Z₀ ⊗ Z₁) (h₀ ≫ Z₀ ◁ h₁ ≫ (α_ _ _ _).inv) ≫ d.adjoint (muE P.ev Z₀ Z₁) ▷ (P.V ⊗ Y₁) =
      P.wrapO Z₀ h₀ ≫ (P.V ⊗ (Z₀ ⊗ P.Vb)) ◁ P.wrapO Z₁ h₁ ≫ (α_ _ _ _).inv := by
  have eR : P.wrapO Z₀ h₀ ≫ (P.V ⊗ (Z₀ ⊗ P.Vb)) ◁ P.wrapO Z₁ h₁ ≫ (α_ _ _ _).inv = 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ (d.adjoint P.ev ▷ Y₀ ≫ (P.Vb ⊗ P.V) ◁ h₁) ⊗≫ ((P.V ⊗ Z₀) ⊗ (P.Vb ⊗ (P.V ⊗ Z₁))) ◁ (d.adjoint P.ev ▷ Y₁) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) := by
    unfold wrapO slide; monoidal
  have e1 : 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ (d.adjoint P.ev ▷ Y₀ ≫ (P.Vb ⊗ P.V) ◁ h₁) ⊗≫ ((P.V ⊗ Z₀) ⊗ (P.Vb ⊗ (P.V ⊗ Z₁))) ◁ (d.adjoint P.ev ▷ Y₁) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) = 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ (𝟙_ C ◁ h₁ ≫ d.adjoint P.ev ▷ (Z₁ ⊗ Y₁)) ⊗≫ ((P.V ⊗ Z₀) ⊗ (P.Vb ⊗ (P.V ⊗ Z₁))) ◁ (d.adjoint P.ev ▷ Y₁) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) := by rw [← whisker_exchange]
  have e2 : 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ (𝟙_ C ◁ h₁ ≫ d.adjoint P.ev ▷ (Z₁ ⊗ Y₁)) ⊗≫ ((P.V ⊗ Z₀) ⊗ (P.Vb ⊗ (P.V ⊗ Z₁))) ◁ (d.adjoint P.ev ▷ Y₁) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) = 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ h₁ ⊗≫ (P.V ⊗ Z₀) ◁ (d.adjoint P.ev ▷ (Z₁ ⊗ Y₁) ≫ (P.Vb ⊗ P.V) ◁ (Z₁ ◁ ((λ_ Y₁).inv ≫ d.adjoint P.ev ▷ Y₁))) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) := by monoidal
  have e3 : 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ h₁ ⊗≫ (P.V ⊗ Z₀) ◁ (d.adjoint P.ev ▷ (Z₁ ⊗ Y₁) ≫ (P.Vb ⊗ P.V) ◁ (Z₁ ◁ ((λ_ Y₁).inv ≫ d.adjoint P.ev ▷ Y₁))) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) = 𝟙 (P.V ⊗ X) ⊗≫ P.V ◁ h₀ ⊗≫ (P.V ⊗ Z₀) ◁ h₁ ⊗≫ (P.V ⊗ Z₀) ◁ (𝟙_ C ◁ (Z₁ ◁ ((λ_ Y₁).inv ≫ d.adjoint P.ev ▷ Y₁)) ≫ d.adjoint P.ev ▷ (Z₁ ⊗ ((P.Vb ⊗ P.V) ⊗ Y₁))) ⊗≫ 𝟙 (((P.V ⊗ (Z₀ ⊗ P.Vb)) ⊗ (P.V ⊗ (Z₁ ⊗ P.Vb))) ⊗ (P.V ⊗ Y₁)) := by rw [← whisker_exchange]
  rw [eR, e1, e2, e3]
  unfold wrapO slide muE kapE
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, d.adjoint_leftUnitor]
  monoidal

/-- The composite of two wraps followed by regroupings, as one wrap. -/
theorem wrapO_comp' {X Y₀ Y₁ Z₀ Z₁ W₀ W₁ : C} (h₀ : X ⟶ Z₀ ⊗ Y₀) (h₁ : Y₀ ⟶ Z₁ ⊗ Y₁)
    (θ₀ : P.V ⊗ (Z₀ ⊗ P.Vb) ⟶ W₀) (θ₁ : P.V ⊗ (Z₁ ⊗ P.Vb) ⟶ W₁) :
    (P.wrapO Z₀ h₀ ≫ θ₀ ▷ (P.V ⊗ Y₀)) ≫ W₀ ◁ (P.wrapO Z₁ h₁ ≫ θ₁ ▷ (P.V ⊗ Y₁)) ≫ (α_ _ _ _).inv =
      P.wrapO (Z₀ ⊗ Z₁) (h₀ ≫ Z₀ ◁ h₁ ≫ (α_ _ _ _).inv) ≫
        (d.adjoint (muE P.ev Z₀ Z₁) ≫ (θ₀ ⊗ₘ θ₁)) ▷ (P.V ⊗ Y₁) := by
  rw [comp_whiskerRight]
  conv_rhs => rw [← Category.assoc, wrapO_comp]
  simp only [whiskerLeft_comp, Category.assoc]
  conv_lhs => rw [← whisker_exchange_assoc]
  rw [tensorHom_def]
  monoidal

/-- A wrap followed by the empty reduction. -/
theorem wrapO_unit' {X Y₀ Z₀ W₀ : C} (h₀ : X ⟶ Z₀ ⊗ Y₀) (θ₀ : P.V ⊗ (Z₀ ⊗ P.Vb) ⟶ W₀) :
    (P.wrapO Z₀ h₀ ≫ θ₀ ▷ (P.V ⊗ Y₀)) ≫ W₀ ◁ (λ_ _).inv ≫ (α_ _ _ _).inv =
      P.wrapO (Z₀ ⊗ 𝟙_ C) (h₀ ≫ Z₀ ◁ (λ_ Y₀).inv ≫ (α_ _ _ _).inv) ≫
        (P.V ◁ ((ρ_ Z₀).hom ▷ P.Vb) ≫ θ₀ ≫ (ρ_ W₀).inv) ▷ (P.V ⊗ Y₀) := by
  have e : h₀ ≫ Z₀ ◁ (λ_ Y₀).inv ≫ (α_ _ _ _).inv = h₀ ≫ (ρ_ Z₀).inv ▷ Y₀ := by monoidal
  rw [e, wrapO_obj]
  monoidal

/-- **Wrapping by a product strand** is wrapping by the second factor and then by the first. -/
theorem wrapO_prod (P' : GStrand T) {X Y : C} (Z : C) (h : X ⟶ Z ⊗ Y) :
    (P.prod P').wrapO Z h = (α_ P.V P'.V X).hom ≫ P.wrapO (P'.V ⊗ (Z ⊗ P'.Vb)) (P'.wrapO Z h) ≫
      (d.adjoint (P.eP P' Z) ⊗ₘ (α_ P.V P'.V Y).inv) := by
  unfold wrapO slide
  simp only [adjoint_eP, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, d.adjoint_leftUnitor, tensorHom_def]
  monoidal

/-- The comparison of two wraps is the slid comparison of the maps (Section 44, prefix closure). -/
theorem wrapO_conj (S' : GStrand T) {X ZJ ZH WJ WH : C} (j : X ⟶ ZJ ⊗ S'.V) (k : X ⟶ ZH ⊗ S'.V)
    (θJ : P.V ⊗ (ZJ ⊗ P.Vb) ⟶ WJ) (θH : P.V ⊗ (ZH ⊗ P.Vb) ⟶ WH) :
    d.adjoint (P.wrapO ZJ j ≫ θJ ▷ (P.V ⊗ S'.V)) ≫ (P.wrapO ZH k ≫ θH ▷ (P.V ⊗ S'.V)) =
      (d.adjoint θJ ≫ (λ_ _).inv) ▷ (P.V ⊗ S'.V) ≫
        P.tensSl S' (𝟙 (𝟙_ C ⊗ P.V)) (d.adjoint j ≫ k) ≫ ((λ_ _).hom ≫ θH) ▷ (P.V ⊗ S'.V) := by
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, wrapO, d.adjoint_whiskerLeft, d.adjoint_associator,
    adjoint_assoc_inv, adjoint_slide, tensSl]
  unfold slide
  rw [tensorHom_def]
  monoidal

end GStrand

namespace RuleD

variable {τ : Type} (r : RuleD T)

/-- The step with a passive object after the rule. -/
def stepV (P : GStrand T) (W : C) : P.V ⊗ (r.U.V ⊗ W) ⟶ (P.V ⊗ (r.B.X ⊗ P.Vb)) ⊗ (P.V ⊗ (r.U'.V ⊗ W)) :=
  P.wrapO r.B.X (r.R ▷ W ≫ (α_ _ _ _).hom)

/-- The rule step `stepV` is natural. -/
theorem stepV_nat (P : GStrand T) {W W' : C} (e : W ⟶ W') :
    P.V ◁ (r.U.V ◁ e) ≫ r.stepV P W' = r.stepV P W ≫ _ ◁ (P.V ◁ (r.U'.V ◁ e)) := by
  unfold stepV
  rw [← GStrand.wrapO_pre, ← GStrand.wrapO_post]
  congr 1
  rw [whisker_exchange_assoc]
  simp only [Category.assoc, associator_naturality_right]

/-- The rule step at a tensor is the step at the first factor, reassociated. -/
theorem stepV_suf (P : GStrand T) (W₁ W₂ : C) :
    r.stepV P (W₁ ⊗ W₂) = P.V ◁ (α_ r.U.V W₁ W₂).inv ≫ (α_ P.V (r.U.V ⊗ W₁) W₂).inv ≫
      r.stepV P W₁ ▷ W₂ ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫ P.V ◁ (α_ _ _ _).hom) := by
  unfold stepV GStrand.wrapO GStrand.slide
  monoidal

/-- The rule step of strands is the wrap of the rule map. -/
theorem stepS_eq_wrapO (P Q : GStrand T) :
    r.stepS P Q = P.wrapO r.B.X (r.R ▷ Q.V ≫ (α_ _ _ _).hom) := by
  unfold stepS GStrand.wrapO
  simp only [whiskerLeft_comp, Category.assoc]

end RuleD

end SymPlGH.Decision.Spaces.Graded
