module

public import SymPlGH.Evaluation.Symmetric.ExtrasWords

/-!
# Strictness of the readings of the first opening with the extras

See Lemma 17.16 and Section 17.
The reading `toExtended χ` of the first opening in the component with the extras, and the
reading `toExtComponent χ` of a unit component, are strict: their tensor and unit comparisons are
identities, and they carry whiskerings, associators and unitors to whiskerings, associators and
unitors. On the strand words with the extras, the generated matrices of the associator and the
unitors read as the associator and the unitors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open OrderedCoordinateMatrix

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal component_congruence
  component_whisker_stable componentPreadditive componentLinear componentMonoidal
  component_monoidal_preadditive component_monoidal_linear to_component_additive to_component_linear
attribute [local instance] toExtendedMonoidal

variable (χ : K.ComponentDatum)

/-- The tensor comparison of the reading with the extras is the identity. -/
theorem toExtended_μ (X Y : K.Opened₁) : Functor.LaxMonoidal.μ (toExtended χ) X Y = 𝟙 _ := by
  unfold toExtended
  erw [Functor.LaxMonoidal.comp_μ]
  have h1 : ∀ A B : χ.ext.Opened₂, Functor.LaxMonoidal.μ (toComponent₂ χ) A B = 𝟙 _ := fun _ _ => rfl
  have h2 : Functor.LaxMonoidal.μ χ.ext.mapO X Y = 𝟙 _ := by
    change (CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map
      (Functor.LaxMonoidal.μ (rangeInclusion χ.ext.E χ.ext.t Φ) X Y) = _
    exact (CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map_id _
  rw [h1, h2]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The unit comparison of the reading with the extras is the identity. -/
theorem toExtended_ε : Functor.LaxMonoidal.ε (toExtended χ) = 𝟙 _ := by
  unfold toExtended
  erw [Functor.LaxMonoidal.comp_ε]
  have h1 : Functor.LaxMonoidal.ε (toComponent₂ χ) = 𝟙 _ := rfl
  have h2 : Functor.LaxMonoidal.ε χ.ext.mapO = 𝟙 _ := by
    change (CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map
      (Functor.LaxMonoidal.ε (rangeInclusion χ.ext.E χ.ext.t Φ)) = _
    exact (CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map_id _
  rw [h1, h2]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The inverse tensorator of the extended functor is the identity. -/
theorem toExtended_δ (X Y : K.Opened₁) : Functor.OplaxMonoidal.δ (toExtended χ) X Y = 𝟙 _ := by
  have h := Functor.Monoidal.μ_δ (toExtended χ) X Y
  rw [toExtended_μ] at h
  erw [Category.id_comp] at h
  exact h

/-- The inverse unitor of the extended functor is the identity. -/
theorem toExtended_η : Functor.OplaxMonoidal.η (toExtended χ) = 𝟙 _ := by
  have h := Functor.Monoidal.ε_η (toExtended χ)
  rw [toExtended_ε] at h
  erw [Category.id_comp] at h
  exact h

/-- The extended functor preserves right whiskering. -/
theorem toExtended_whiskerRight {X Y : K.Opened₁} (f : X ⟶ Y) (Z : K.Opened₁) :
    (toExtended χ).map (f ▷ Z) = (toExtended χ).map f ▷ (toExtended χ).obj Z := by
  rw [Functor.Monoidal.map_whiskerRight, toExtended_δ, toExtended_μ]
  erw [Category.id_comp, Category.comp_id]

/-- The extended functor preserves left whiskering. -/
theorem toExtended_whiskerLeft (Z : K.Opened₁) {X Y : K.Opened₁} (f : X ⟶ Y) :
    (toExtended χ).map (Z ◁ f) = (toExtended χ).obj Z ◁ (toExtended χ).map f := by
  rw [Functor.Monoidal.map_whiskerLeft, toExtended_δ, toExtended_μ]
  erw [Category.id_comp, Category.comp_id]

/-- The extended functor preserves the associator. -/
theorem toExtended_associator_hom (X Y Z : K.Opened₁) :
    (toExtended χ).map (α_ X Y Z).hom =
      (α_ ((toExtended χ).obj X) ((toExtended χ).obj Y) ((toExtended χ).obj Z)).hom := by
  rw [Functor.Monoidal.map_associator, toExtended_δ, toExtended_δ, toExtended_μ, toExtended_μ]
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
    Category.comp_id]

/-- The extended functor preserves the inverse associator. -/
theorem toExtended_associator_inv (X Y Z : K.Opened₁) :
    (toExtended χ).map (α_ X Y Z).inv =
      (α_ ((toExtended χ).obj X) ((toExtended χ).obj Y) ((toExtended χ).obj Z)).inv := by
  rw [Functor.Monoidal.map_associator_inv, toExtended_δ, toExtended_δ, toExtended_μ, toExtended_μ]
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
    Category.comp_id]

/-- The extended functor preserves the left unitor. -/
theorem toExtended_leftUnitor_hom (X : K.Opened₁) :
    (toExtended χ).map (λ_ X).hom = (λ_ ((toExtended χ).obj X)).hom := by
  rw [Functor.Monoidal.map_leftUnitor, toExtended_δ, toExtended_η]
  erw [id_whiskerRight, Category.id_comp, Category.id_comp]

/-- The extended functor preserves the inverse left unitor. -/
theorem toExtended_leftUnitor_inv (X : K.Opened₁) :
    (toExtended χ).map (λ_ X).inv = (λ_ ((toExtended χ).obj X)).inv := by
  rw [Functor.Monoidal.map_leftUnitor_inv, toExtended_ε, toExtended_μ]
  erw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The extended functor preserves the right unitor. -/
theorem toExtended_rightUnitor_hom (X : K.Opened₁) :
    (toExtended χ).map (ρ_ X).hom = (ρ_ ((toExtended χ).obj X)).hom := by
  rw [Functor.Monoidal.map_rightUnitor, toExtended_δ, toExtended_η]
  erw [whiskerLeft_id, Category.id_comp, Category.id_comp]

/-- The extended functor preserves the inverse right unitor. -/
theorem toExtended_rightUnitor_inv (X : K.Opened₁) :
    (toExtended χ).map (ρ_ X).inv = (ρ_ ((toExtended χ).obj X)).inv := by
  rw [Functor.Monoidal.map_rightUnitor_inv, toExtended_ε, toExtended_μ]
  erw [whiskerLeft_id, Category.id_comp, Category.comp_id]

/-! ### The reading of a unit component with the extras -/

/-- The functor to the extended component preserves right whiskering. -/
theorem toExtComponent_whiskerRight {X Y : K.Component χ} (f : X ⟶ Y) (Z : K.Component χ) :
    (toExtComponent χ).map (f ▷ Z) = (toExtComponent χ).map f ▷ (toExtComponent χ).obj Z := by
  obtain ⟨g, rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) f
  exact toExtended_whiskerRight χ g Z.as

/-- The functor to the extended component preserves left whiskering. -/
theorem toExtComponent_whiskerLeft (Z : K.Component χ) {X Y : K.Component χ} (f : X ⟶ Y) :
    (toExtComponent χ).map (Z ◁ f) = (toExtComponent χ).obj Z ◁ (toExtComponent χ).map f := by
  obtain ⟨g, rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) f
  exact toExtended_whiskerLeft χ Z.as g

/-- The functor to the extended component preserves the associator. -/
theorem toExtComponent_associator_hom (X Y Z : K.Component χ) :
    (toExtComponent χ).map (α_ X Y Z).hom =
      (α_ ((toExtComponent χ).obj X) ((toExtComponent χ).obj Y) ((toExtComponent χ).obj Z)).hom :=
  toExtended_associator_hom χ X.as Y.as Z.as

/-- The functor to the extended component preserves the inverse associator. -/
theorem toExtComponent_associator_inv (X Y Z : K.Component χ) :
    (toExtComponent χ).map (α_ X Y Z).inv =
      (α_ ((toExtComponent χ).obj X) ((toExtComponent χ).obj Y) ((toExtComponent χ).obj Z)).inv :=
  toExtended_associator_inv χ X.as Y.as Z.as

/-- The functor to the extended component preserves the left unitor. -/
theorem toExtComponent_leftUnitor_hom (X : K.Component χ) :
    (toExtComponent χ).map (λ_ X).hom = (λ_ ((toExtComponent χ).obj X)).hom :=
  toExtended_leftUnitor_hom χ X.as

/-- The functor to the extended component preserves the inverse left unitor. -/
theorem toExtComponent_leftUnitor_inv (X : K.Component χ) :
    (toExtComponent χ).map (λ_ X).inv = (λ_ ((toExtComponent χ).obj X)).inv :=
  toExtended_leftUnitor_inv χ X.as

/-- The functor to the extended component preserves the right unitor. -/
theorem toExtComponent_rightUnitor_hom (X : K.Component χ) :
    (toExtComponent χ).map (ρ_ X).hom = (ρ_ ((toExtComponent χ).obj X)).hom :=
  toExtended_rightUnitor_hom χ X.as

/-- The functor to the extended component preserves the inverse right unitor. -/
theorem toExtComponent_rightUnitor_inv (X : K.Component χ) :
    (toExtComponent χ).map (ρ_ X).inv = (ρ_ ((toExtComponent χ).obj X)).inv :=
  toExtended_rightUnitor_inv χ X.as

/-! ### The structural matrices on the strand words with the extras -/

/-- The generated map of the associator matrix is the associator of the word objects. -/
theorem genQ₂_associator (A B D : Word Unit) :
    genQ₂ χ (A := .tensor (.tensor A B) D) (B := .tensor A (.tensor B D))
      (ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim A) (Word.Index F₁.dim B) (Word.Index F₁.dim D)))
      (homSpan_le_extend _ _ (F₁.read_mem (.assoc A B D))) =
      (α_ (wQ₂ χ A) (wQ₂ χ B) (wQ₂ χ D)).hom := by
  refine (toExtComponent_genQ (χ := χ) (F₁.read_mem (.assoc A B D))).trans ?_
  have h := genQ_assoc (K := K) (χ := χ) A B D
  erw [Iso.refl_hom, Iso.refl_inv, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.id_comp, Category.comp_id, Category.comp_id] at h
  exact (congrArg (toExtComponent χ).map h).trans (toExtComponent_associator_hom χ _ _ _)

/-- The generated map of the left unitor matrix is the left unitor of the word object. -/
theorem genQ₂_leftUnitor (A : Word Unit) :
    genQ₂ χ (A := .tensor .empty A) (B := A)
      (ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim A) Unit))
      (homSpan_le_extend _ _ (F₁.read_mem (.unitL A))) =
      (λ_ (wQ₂ χ A)).hom := by
  refine (toExtComponent_genQ (χ := χ) (F₁.read_mem (.unitL A))).trans ?_
  have h := genQ_leftUnitor (K := K) (χ := χ) A
  erw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.id_comp] at h
  exact (congrArg (toExtComponent χ).map h).trans (toExtComponent_leftUnitor_hom χ _)

/-- The generated map of the right unitor matrix is the right unitor of the word object. -/
theorem genQ₂_rightUnitor (A : Word Unit) :
    genQ₂ χ (A := .tensor A .empty) (B := A)
      (ofEquiv (Equiv.prodUnique (Word.Index F₁.dim A) Unit))
      (homSpan_le_extend _ _ (F₁.read_mem (.unitR A))) =
      (ρ_ (wQ₂ χ A)).hom := by
  refine (toExtComponent_genQ (χ := χ) (F₁.read_mem (.unitR A))).trans ?_
  have h := genQ_rightUnitor (K := K) (χ := χ) A
  erw [Iso.refl_hom, Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.id_comp] at h
  exact (congrArg (toExtComponent χ).map h).trans (toExtComponent_rightUnitor_hom χ _)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
