module

public import SymPlGH.Evaluation.Symmetric.ExtensionWords

/-!
# Included ranges passing the extras are central with the extras

See Section 17. Every range with the extras is a retract of
the included word of its idempotent (`toExtWord`, `fromExtWord`). A range `Y` of `F₁` passing the extras
passes every map between included words; its half-braiding past a range `Z` with the extras is the
included braiding past the word of `Z`, cut down by the retraction (`extBraid`). It is natural (the
cut-down map between words is passed), invertible (the idempotent is passed), monoidal (the hexagon
of passed maps), equal to the included braiding on included ranges (`extBraid_incl`), and every map
of ranges of `F₁` between two such ranges commutes with it (`extCenterMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces CodeOpeningData

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {E : Word Unit → Word Unit → Type}
  {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y}

section Retract

variable (Φ E t)

/-- A range with the extras into the included word of its idempotent. -/
def toExtWord (Z : ExtRanges (extendAlphabet F₁ E t)) : Z ⟶ extWord Φ E t Z.obj.X.word :=
  ObjectProperty.homMk ⟨Z.obj.p, by
    change Z.obj.p ≫ Z.obj.p ≫ liftHom E t (wordP (F₁ := F₁) Z.obj.X.word) = Z.obj.p
    rw [liftHom_wordP', Category.comp_id, Z.obj.idem]⟩

/-- The included word of the idempotent onto the range. -/
def fromExtWord (Z : ExtRanges (extendAlphabet F₁ E t)) : extWord Φ E t Z.obj.X.word ⟶ Z :=
  ObjectProperty.homMk ⟨Z.obj.p, by
    change liftHom E t (wordP (F₁ := F₁) Z.obj.X.word) ≫ Z.obj.p ≫ Z.obj.p = Z.obj.p
    rw [liftHom_wordP', Category.id_comp, Z.obj.idem]⟩

/-- The map to the extended word followed by the map back is the identity. -/
@[reassoc]
theorem toExtWord_fromExtWord (Z : ExtRanges (extendAlphabet F₁ E t)) :
    toExtWord Φ E t Z ≫ fromExtWord Φ E t Z = 𝟙 Z :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ Z.obj.idem)

/-- The map to the extended word of a tensor product is the tensor of the maps. -/
theorem toExtWord_tensor (Z Z' : ExtRanges (extendAlphabet F₁ E t)) :
    toExtWord Φ E t (Z ⊗ Z') = toExtWord Φ E t Z ⊗ₘ toExtWord Φ E t Z' :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The map from the extended word of a tensor product is the tensor of the maps. -/
theorem fromExtWord_tensor (Z Z' : ExtRanges (extendAlphabet F₁ E t)) :
    fromExtWord Φ E t (Z ⊗ Z') = fromExtWord Φ E t Z ⊗ₘ fromExtWord Φ E t Z' :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- An included range into the included word of its idempotent. -/
def toStrict (Z : Φ.Ranges) : Z ⟶ strictWord Φ Z.obj.X.word :=
  ObjectProperty.homMk ⟨Z.obj.p, by
    change Z.obj.p ≫ Z.obj.p ≫ wordP (F₁ := F₁) Z.obj.X.word = Z.obj.p
    rw [wordP_eq, Category.comp_id, Z.obj.idem]⟩

/-- The included word of the idempotent onto an included range. -/
def fromStrict (Z : Φ.Ranges) : strictWord Φ Z.obj.X.word ⟶ Z :=
  ObjectProperty.homMk ⟨Z.obj.p, by
    change wordP (F₁ := F₁) Z.obj.X.word ≫ Z.obj.p ≫ Z.obj.p = Z.obj.p
    rw [wordP_eq, Category.id_comp, Z.obj.idem]⟩

/-- The map to the strict range followed by the map back is the identity. -/
theorem toStrict_fromStrict (Z : Φ.Ranges) : toStrict Φ Z ≫ fromStrict Φ Z = 𝟙 Z :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ Z.obj.idem)

/-- The map to the extended word of an included range is the included map. -/
theorem toExtWord_incl (Z : Φ.Ranges) :
    toExtWord Φ E t ((rangeInclusion E t Φ).obj Z) = (rangeInclusion E t Φ).map (toStrict Φ Z) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The map from the extended word of an included range is the included map. -/
theorem fromExtWord_incl (Z : Φ.Ranges) :
    fromExtWord Φ E t ((rangeInclusion E t Φ).obj Z) = (rangeInclusion E t Φ).map (fromStrict Φ Z) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

end Retract

/-- The passage of an included range is natural in the range it passes. -/
theorem inclPassage_natural_right (Y : Φ.Ranges) {Z Z' : Φ.Ranges} (g : Z ⟶ Z') :
    ((rangeInclusion E t Φ).obj Y ◁ (rangeInclusion E t Φ).map g) ≫ (inclPassage Φ E t Y Z').hom =
      (inclPassage Φ E t Y Z).hom ≫ ((rangeInclusion E t Φ).map g ▷ (rangeInclusion E t Φ).obj Y) := by
  have h := congrArg (rangeInclusion E t Φ).map (BraidedCategory.braiding_naturality_right Y g)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← incl_whiskerRight,
    ← incl_whiskerLeft] at h
  exact h

variable {Y : Φ.Ranges} (hY : PassesExtras (Φ := Φ) (E := E) (t := t) Y)

include hY in
/-- The idempotent of a range, as a map of its word, is passed. -/
theorem passes_idem (Z : ExtRanges (extendAlphabet F₁ E t)) :
    ((rangeInclusion E t Φ).obj Y ◁ (fromExtWord Φ E t Z ≫ toExtWord Φ E t Z)) ≫
        (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).hom =
      (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).hom ≫
        ((fromExtWord Φ E t Z ≫ toExtWord Φ E t Z) ▷ (rangeInclusion E t Φ).obj Y) :=
  passes_word hY _

/-- **The half-braiding of an included range passing the extras** past a range with the extras. -/
def extBraid (Z : ExtRanges (extendAlphabet F₁ E t)) :
    (rangeInclusion E t Φ).obj Y ⊗ Z ≅ Z ⊗ (rangeInclusion E t Φ).obj Y where
  hom := ((rangeInclusion E t Φ).obj Y ◁ toExtWord Φ E t Z) ≫
    (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).hom ≫ (fromExtWord Φ E t Z ▷ (rangeInclusion E t Φ).obj Y)
  inv := (toExtWord Φ E t Z ▷ (rangeInclusion E t Φ).obj Y) ≫
    (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).inv ≫ ((rangeInclusion E t Φ).obj Y ◁ fromExtWord Φ E t Z)
  hom_inv_id := by
    have h := passes_idem hY Z
    have h' : (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).hom ≫
        ((fromExtWord Φ E t Z ≫ toExtWord Φ E t Z) ▷ (rangeInclusion E t Φ).obj Y) ≫
          (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).inv =
        ((rangeInclusion E t Φ).obj Y ◁ (fromExtWord Φ E t Z ≫ toExtWord Φ E t Z)) := by
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, toExtWord_fromExtWord_assoc, toExtWord_fromExtWord, MonoidalCategory.whiskerLeft_id]
  inv_hom_id := by
    have h := passes_idem hY Z
    have h' : (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).inv ≫
        ((rangeInclusion E t Φ).obj Y ◁ (fromExtWord Φ E t Z ≫ toExtWord Φ E t Z)) ≫
          (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).hom =
        ((fromExtWord Φ E t Z ≫ toExtWord Φ E t Z) ▷ (rangeInclusion E t Φ).obj Y) := by
      rw [h, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h', ← comp_whiskerRight,
      ← comp_whiskerRight]
    simp only [Category.assoc, toExtWord_fromExtWord_assoc, toExtWord_fromExtWord, id_whiskerRight]

include hY in
/-- The underlying arrow of the extended braiding at a range is the included passage of that range. -/
theorem extBraid_hom (Z : ExtRanges (extendAlphabet F₁ E t)) :
    (extBraid hY Z).hom = ((rangeInclusion E t Φ).obj Y ◁ toExtWord Φ E t Z) ≫
      (inclPassage Φ E t Y (strictWord Φ Z.obj.X.word)).hom ≫
        (fromExtWord Φ E t Z ▷ (rangeInclusion E t Φ).obj Y) := rfl

/-- The half-braiding is natural. -/
theorem extBraid_natural {Z Z' : ExtRanges (extendAlphabet F₁ E t)} (f : Z ⟶ Z') :
    ((rangeInclusion E t Φ).obj Y ◁ f) ≫ (extBraid hY Z').hom =
      (extBraid hY Z).hom ≫ (f ▷ (rangeInclusion E t Φ).obj Y) := by
  let F := fromExtWord Φ E t Z ≫ f ≫ toExtWord Φ E t Z'
  have hF := passes_word hY F
  unfold Passes at hF
  have e1 : f ≫ toExtWord Φ E t Z' = toExtWord Φ E t Z ≫ F := by
    simp only [F, toExtWord_fromExtWord_assoc]
  have e2 : F ≫ fromExtWord Φ E t Z' = fromExtWord Φ E t Z ≫ f := by
    simp only [F, Category.assoc, toExtWord_fromExtWord, Category.comp_id]
  rw [extBraid_hom, extBraid_hom, ← MonoidalCategory.whiskerLeft_comp_assoc, e1,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hF, ← comp_whiskerRight, e2,
    comp_whiskerRight]
  simp only [Category.assoc]

/-- On an included range the half-braiding is the included braiding. -/
theorem extBraid_incl (Z : Φ.Ranges) :
    (extBraid hY ((rangeInclusion E t Φ).obj Z)).hom = (inclPassage Φ E t Y Z).hom := by
  have h := inclPassage_natural_right (E := E) (t := t) Y (toStrict Φ Z)
  rw [extBraid_hom, toExtWord_incl, fromExtWord_incl]
  calc _ = (inclPassage Φ E t Y Z).hom ≫ (((rangeInclusion E t Φ).map (toStrict Φ Z) ≫
        (rangeInclusion E t Φ).map (fromStrict Φ Z)) ▷ (rangeInclusion E t Φ).obj Y) := by
        rw [comp_whiskerRight, ← reassoc_of% h]
        rfl
    _ = _ := by
        rw [← CategoryTheory.Functor.map_comp, toStrict_fromStrict, CategoryTheory.Functor.map_id,
          id_whiskerRight, Category.comp_id]

/-- The extended braiding of a word is the included passage of the strict word. -/
theorem extBraid_word (W : Word Unit) :
    extBraid hY (extWord Φ E t W) = inclPassage Φ E t Y (strictWord Φ W) :=
  Iso.ext (extBraid_incl hY (strictWord Φ W))

/-- The half-braiding is monoidal. -/
theorem extBraid_monoidal (U U' : ExtRanges (extendAlphabet F₁ E t)) :
    (extBraid hY (U ⊗ U')).hom = (tensorPassage _ (extBraid hY U) (extBraid hY U')).hom := by
  have hpass : ∀ {P Q : ExtRanges (extendAlphabet F₁ E t)} (f : P ⟶ Q),
      Passes _ (extBraid hY P) (extBraid hY Q) f := fun f => extBraid_natural hY f
  have ht := passes_tensor (hpass (toExtWord Φ E t U)) (hpass (toExtWord Φ E t U'))
  unfold Passes at ht
  rw [extBraid_word, extBraid_word, ← inclPassage_tensor] at ht
  rw [extBraid_hom, toExtWord_tensor, fromExtWord_tensor]
  erw [reassoc_of% ht, ← comp_whiskerRight]
  rw [tensorHom_comp_tensorHom, toExtWord_fromExtWord, toExtWord_fromExtWord, id_tensorHom_id, id_whiskerRight,
    Category.comp_id]

/-- **The half-braiding past the ranges with the extras.** -/
def extHalfBraiding : HalfBraiding ((rangeInclusion E t Φ).obj Y) where
  β := extBraid hY
  monoidal U U' := extBraid_monoidal hY U U'
  naturality f := extBraid_natural hY f

/-- **An included range passing the extras, as a central object with the extras.** -/
def extCenter : Center (ExtRanges (extendAlphabet F₁ E t)) :=
  ⟨(rangeInclusion E t Φ).obj Y, extHalfBraiding hY⟩

/-- A map of ranges of `F₁` between two ranges passing the extras commutes with the
half-braidings. -/
def extCenterMap {Y' : Φ.Ranges} (hY' : PassesExtras (Φ := Φ) (E := E) (t := t) Y') (φ : Y ⟶ Y') :
    extCenter hY ⟶ extCenter hY' where
  f := (rangeInclusion E t Φ).map φ
  comm U := by
    change ((rangeInclusion E t Φ).map φ ▷ U) ≫ (extBraid hY' U).hom =
      (extBraid hY U).hom ≫ (U ◁ (rangeInclusion E t Φ).map φ)
    rw [extBraid_hom, extBraid_hom, ← whisker_exchange_assoc, reassoc_of% (inclPassage_natural φ _),
      whisker_exchange]
    simp only [Category.assoc]

section Unitary

variable (Φ E t) in
/-- The adjoint of the map to the extended word is the map back. -/
theorem adjoint_toExtWord (Z : ExtRanges (extendAlphabet F₁ E t)) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint (toExtWord Φ E t Z) = fromExtWord Φ E t Z :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ Z.property)

variable (Φ E t) in
/-- The adjoint of the map from the extended word is the map to it. -/
theorem adjoint_fromExtWord (Z : ExtRanges (extendAlphabet F₁ E t)) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint (fromExtWord Φ E t Z) = toExtWord Φ E t Z :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ Z.property)

/-- **The half-braiding is unitary.** -/
theorem extBraid_unitary (Z : ExtRanges (extendAlphabet F₁ E t)) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint (extBraid hY Z).hom = (extBraid hY Z).inv := by
  rw [extBraid_hom, (extRangeDagger (extendAlphabet F₁ E t)).adjoint_comp,
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint_comp,
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint_whiskerLeft,
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint_whiskerRight, adjoint_toExtWord, adjoint_fromExtWord,
    inclPassage_unitary, Category.assoc]
  rfl

end Unitary

end SymPlGH.Evaluation.Symmetric
