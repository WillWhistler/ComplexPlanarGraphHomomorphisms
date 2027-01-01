module

public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
public import SymPlGH.Evaluation.Odd.Fine.BalFrobenius

/-!
# The passage of an object through every word, cabled from its passages through the letters

Lemma 13.19, Lemma 15.16, Section 44 (detectors).

In the balanced word category, unitary passages `Z ⊗ a → a ⊗ Z` of an object `Z` through every
letter `a` extend to every word by the unitors on the empty word and the cable on a product
(`wordPass`). The cable of unitary passages is unitary (`cable_unitary`, `cable_unitary'`), so the
object with these passages is a detector (`wordDetector`): its passage through a product is the
cable by definition and through the unit is the unitor composite.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces

universe u v

section Cable

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {D : MonoidalDagger C}

/-- The cable of two passages of `Z`. -/
def cablePass' {Z U W : C} (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z) : Z ⊗ (U ⊗ W) ⟶ (U ⊗ W) ⊗ Z :=
  (α_ _ _ _).inv ≫ a ▷ W ≫ (α_ _ _ _).hom ≫ U ◁ b ≫ (α_ _ _ _).inv

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv (X Y W : C) : D.adjoint (α_ X Y W).inv = (α_ X Y W).hom := by
  rw [← D.adjoint_associator, D.adjoint_adjoint]

/-- The adjoint of a cable of passages, through associators. -/
theorem cable_adjoint {Z U W : C} (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z) :
    D.adjoint (cablePass' a b) = (α_ _ _ _).hom ≫ U ◁ D.adjoint b ≫ (α_ _ _ _).inv ≫
      D.adjoint a ▷ W ≫ (α_ _ _ _).hom := by
  simp only [cablePass', D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
    D.adjoint_associator, adjoint_associator_inv, Category.assoc]

/-- The cable of two coisometric passages is coisometric. -/
theorem cable_unitary {Z U W : C} {a : Z ⊗ U ⟶ U ⊗ Z} {b : Z ⊗ W ⟶ W ⊗ Z}
    (ha : D.adjoint a ≫ a = 𝟙 _) (hb : D.adjoint b ≫ b = 𝟙 _) :
    D.adjoint (cablePass' a b) ≫ cablePass' a b = 𝟙 _ := by
  rw [cable_adjoint, cablePass']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ha, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hb,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- The cable of two isometric passages is isometric. -/
theorem cable_unitary' {Z U W : C} {a : Z ⊗ U ⟶ U ⊗ Z} {b : Z ⊗ W ⟶ W ⊗ Z}
    (ha : a ≫ D.adjoint a = 𝟙 _) (hb : b ≫ D.adjoint b = 𝟙 _) :
    cablePass' a b ≫ D.adjoint (cablePass' a b) = 𝟙 _ := by
  rw [cable_adjoint, cablePass']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hb, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, ha,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end Cable

section Word

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : Chains.RefFrobenius K} {L : Type}
  {A : L → Chains.BimCat F}

/-- **The passage of `Z` through a word**, cabled from its passages through the letters. -/
def wordPass (Z : BalObj A) (lp : ∀ l, Z ⊗ letterObj A l ⟶ letterObj A l ⊗ Z) :
    ∀ w : Word L, Z ⊗ (⟨w⟩ : BalObj A) ⟶ (⟨w⟩ : BalObj A) ⊗ Z
  | .empty => (ρ_ Z).hom ≫ (λ_ Z).inv
  | .letter l => lp l
  | .tensor U W => cablePass' (wordPass Z lp U) (wordPass Z lp W)

variable (Z : BalObj A) (lp : ∀ l, Z ⊗ letterObj A l ⟶ letterObj A l ⊗ Z)
  (hu : ∀ l, (BalObj.monoidalDagger A).adjoint (lp l) ≫ lp l = 𝟙 _)
  (hu' : ∀ l, lp l ≫ (BalObj.monoidalDagger A).adjoint (lp l) = 𝟙 _)

include hu in
/-- The passage of an object through every word, cabled from unitary letter passages, is a
    coisometry. -/
theorem wordPass_unitary : ∀ w : Word L,
    (BalObj.monoidalDagger A).adjoint (wordPass Z lp w) ≫ wordPass Z lp w = 𝟙 _
  | .empty => by
    change (BalObj.monoidalDagger A).adjoint ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv = 𝟙 _
    have hl : (BalObj.monoidalDagger A).adjoint (λ_ Z).inv = (λ_ Z).hom := by
      rw [← (BalObj.monoidalDagger A).adjoint_leftUnitor, (BalObj.monoidalDagger A).adjoint_adjoint]
    rw [(BalObj.monoidalDagger A).adjoint_comp, hl, (BalObj.monoidalDagger A).adjoint_rightUnitor]
    simp
  | .letter l => hu l
  | .tensor U W => cable_unitary (wordPass_unitary U) (wordPass_unitary W)

include hu' in
/-- The passage of an object through every word, cabled from unitary letter passages, is an
    isometry. -/
theorem wordPass_unitary' : ∀ w : Word L,
    wordPass Z lp w ≫ (BalObj.monoidalDagger A).adjoint (wordPass Z lp w) = 𝟙 _
  | .empty => by
    change ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ (BalObj.monoidalDagger A).adjoint ((ρ_ Z).hom ≫ (λ_ Z).inv) = 𝟙 _
    have hl : (BalObj.monoidalDagger A).adjoint (λ_ Z).inv = (λ_ Z).hom := by
      rw [← (BalObj.monoidalDagger A).adjoint_leftUnitor, (BalObj.monoidalDagger A).adjoint_adjoint]
    rw [(BalObj.monoidalDagger A).adjoint_comp, hl, (BalObj.monoidalDagger A).adjoint_rightUnitor]
    simp
  | .letter l => hu' l
  | .tensor U W => cable_unitary' (wordPass_unitary' U) (wordPass_unitary' W)

/-- **An object with unitary passages through the letters is a detector**, its passages through the
words cabled. -/
def wordDetector : DetectorPassage (BalObj.monoidalDagger A) where
  obj := Z
  pass T := wordPass Z lp T.word
  tensor _ _ := rfl
  unit := rfl
  unitary T := wordPass_unitary Z lp hu T.word
  unitary' T := wordPass_unitary' Z lp hu' T.word

/-- The word detector passes a letter by the given letter passage. -/
theorem wordDetector_pass_letter (l : L) : (wordDetector Z lp hu hu').pass (letterObj A l) = lp l := rfl

/-- The word detector passes a tensor product by the cable of its passages. -/
theorem wordDetector_pass_tensor (T T' : BalObj A) :
    (wordDetector Z lp hu hu').pass (T ⊗ T') =
      cablePass' ((wordDetector Z lp hu hu').pass T) ((wordDetector Z lp hu hu').pass T') := rfl

end Word

end SymPlGH.Evaluation.Odd.Fine
