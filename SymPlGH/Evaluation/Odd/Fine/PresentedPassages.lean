module

public import SymPlGH.Evaluation.Odd.Fine.PresentedPowers

/-!
# Cabled passages read by padded presentations (Lemma 15.16)

Lemma 15.16 (on a tensor product the left changes are applied from left to right).

For padded presentations over a coordinate reading:

* `readsL₂_cable`: the passage of a letter through `Z₁ ⊗ Z₂`, cabled from its passages through `Z₁` and `Z₂`, is read
  as the cable of their readings;
* `readsL₂_tensorLeft`: the passage of `A ⊗ B` through `Z`, from the passages of `A` and of `B`, is read as the
  corresponding composite of their readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **A cabled passage is read as the cable of the readings** of its two passages. -/
theorem readsL₂_cable {A Z₁ Z₂ : C} {Pa : PaddingPresentations κ M H A} {Q₁ : PaddingPresentations κ M H Z₁}
    {Q₂ : PaddingPresentations κ M H Z₂} (p : Passage d A Z₁) (q : Passage d A Z₂)
    {T₁ : Pa.Xo ⊗ Q₁.Xo ⟶ Q₁.Xo ⊗ Pa.Xo} {T₂ : Pa.Xo ⊗ Q₂.Xo ⟶ Q₂.Xo ⊗ Pa.Xo}
    (h₁ : ReadsL₂ (tensor Pa Q₁) (tensor Q₁ Pa) p.map T₁) (h₂ : ReadsL₂ (tensor Pa Q₂) (tensor Q₂ Pa) q.map T₂) :
    ReadsL₂ (tensor Pa (tensor Q₁ Q₂)) (tensor (tensor Q₁ Q₂) Pa) (p.cable q).map
      ((α_ Pa.Xo Q₁.Xo Q₂.Xo).inv ≫ (T₁ ▷ Q₂.Xo) ≫ (α_ Q₁.Xo Pa.Xo Q₂.Xo).hom ≫ (Q₁.Xo ◁ T₂) ≫
        (α_ Q₁.Xo Q₂.Xo Pa.Xo).inv) := by
  intro X
  have e₁ := readsL₂_assoc_inv Pa Q₁ Q₂ X
  have e₂ := readsL₂_whiskerRight Q₂ h₁ X
  have e₃ := readsL₂_assoc Q₁ Pa Q₂ X
  have e₄ := readsL₂_whiskerLeft Q₁ h₂ X
  have e₅ := readsL₂_assoc_inv Q₁ Q₂ Pa X
  simp only [Passage.cable, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃, e₄, e₅]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor Pa (tensor Q₁ Q₂)).presL X).hom ≫ f ▷ κ.obj ((M ⊗ X) ⊗ H) ≫
    ((tensor (tensor Q₁ Q₂) Pa).presL X).inv)
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))

/-- **The passage of a tensor product is read as the composite of the readings** of the passages of its factors. -/
theorem readsL₂_tensorLeft {A B Z : C} {Pa : PaddingPresentations κ M H A} {Pb : PaddingPresentations κ M H B}
    {Q : PaddingPresentations κ M H Z} (p : Passage d A Z) (q : Passage d B Z)
    {T₁ : Pa.Xo ⊗ Q.Xo ⟶ Q.Xo ⊗ Pa.Xo} {T₂ : Pb.Xo ⊗ Q.Xo ⟶ Q.Xo ⊗ Pb.Xo}
    (h₁ : ReadsL₂ (tensor Pa Q) (tensor Q Pa) p.map T₁) (h₂ : ReadsL₂ (tensor Pb Q) (tensor Q Pb) q.map T₂) :
    ReadsL₂ (tensor (tensor Pa Pb) Q) (tensor Q (tensor Pa Pb)) (p.tensorLeft q).map
      ((α_ Pa.Xo Pb.Xo Q.Xo).hom ≫ (Pa.Xo ◁ T₂) ≫ (α_ Pa.Xo Q.Xo Pb.Xo).inv ≫ (T₁ ▷ Pb.Xo) ≫
        (α_ Q.Xo Pa.Xo Pb.Xo).hom) := by
  intro X
  have e₁ := readsL₂_assoc Pa Pb Q X
  have e₂ := readsL₂_whiskerLeft Pa h₂ X
  have e₃ := readsL₂_assoc_inv Pa Q Pb X
  have e₄ := readsL₂_whiskerRight Pb h₁ X
  have e₅ := readsL₂_assoc Q Pa Pb X
  simp only [Passage.tensorLeft, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃, e₄, e₅]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor (tensor Pa Pb) Q).presL X).hom ≫ f ▷ κ.obj ((M ⊗ X) ⊗ H) ≫
    ((tensor Q (tensor Pa Pb)).presL X).inv)
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))

end SymPlGH.Evaluation.Odd.Fine
