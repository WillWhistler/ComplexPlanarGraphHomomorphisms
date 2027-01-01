module

public import SymPlGH.Evaluation.Symmetric.ExtrasHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ReadingComponent
public import SymPlGH.Evaluation.Symmetric.ReadingSteps
public import SymPlGH.Evaluation.Symmetric.CodeCopyPass

/-!
# The read crossings through the component with the extras and the projection completion

See Lemmas 17.16 and 17.19 (the passage of a projected object past every object with the extras).
The comparisons of the inclusion
into the extended opening and of the projection onto the component with the extras are identities, so a read crossing
in the component with the extras is the image of the read crossing in the ranges with the extras
(`readingToComponent₂_cross`). A crossing in the ranges with the extras that is the braiding of two ranges, carried by
an isomorphism on one factor and by the retraction onto the word of the other, is carried to the braiding of the unit
component read with the extras (`toComponent₂_crossForm`, from `braidQ₂_ranges`). In the projection completion the
crossing of a reading, whiskered by a map into the first factor, has the read crossing as its underlying map
(`GeneratedReading.toProjections_whiskerCross_f`). A crossing carried along an isomorphism and a retraction, past the
corner of an idempotent passed by the crossing, is the compressed crossing (`corner_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

section ProjCross

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {L : Type} {A : Alphabet L}

attribute [local instance] IdempotentCompletion.monoidal karoubiLinear CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

/-- **The crossing of a reading in the projection completion, whiskered by a map into its first factor**, has as
underlying map the underlying map of the whiskered map tensored with the identity, followed by the read crossing. -/
theorem GeneratedReading.toProjections_whiskerCross_f (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ (DaggerKaroubi D.toComplexDagger)) ≠ 0) {P : DaggerKaroubi D.toComplexDagger} {U V : Word L}
    (a : P ⟶ (R.toProjections hR live).w U) (g : A.homSpan (.tensor U V) (.tensor V U)) :
    ((a ▷ (R.toProjections hR live).w V) ≫ (((R.toProjections hR live).e U V).inv ≫
        (R.toProjections hR live).G g ≫ ((R.toProjections hR live).e V U).hom)).hom.f =
      (a.hom.f ⊗ₘ 𝟙 (R.w V)) ≫ ((R.e U V).inv ≫ R.G g ≫ (R.e V U).hom) := by
  change (a.hom.f ⊗ₘ 𝟙 (R.w V)) ≫ (((IdempotentCompletion.includeTensorIso (R.w U) (R.w V)).hom.f ≫
    (R.e U V).inv) ≫ R.G g ≫ ((R.e V U).hom ≫ (IdempotentCompletion.includeTensorIso (R.w V) (R.w U)).inv.f)) = _
  rw [IdempotentCompletion.includeTensorIso_hom_f, IdempotentCompletion.includeTensorIso_inv_f]
  erw [Category.id_comp, Category.comp_id]

end ProjCross

/-- **A crossing past the corner of an idempotent**: when the crossing `b` commutes with the idempotent `p` on its
first factor, the crossing carried along `h` with inverse `h'` and the retraction `t` with section `f`, precomposed
with the corner `p ≫ h`, is the compressed crossing `(p ▷ B) ≫ b` cut down by the retraction, followed by the
corner. -/
theorem corner_cross {C : Type*} [Category C] [MonoidalCategory C] {A S B Yo : C}
    (p : A ⟶ A) (hp : p ≫ p = p) (h : A ⟶ S) (h' : S ⟶ A) (hh : h ≫ h' = 𝟙 A) (t : Yo ⟶ B) (f : B ⟶ Yo)
    (b : A ⊗ B ⟶ B ⊗ A) (hb : (p ▷ B) ≫ b = b ≫ (B ◁ p)) :
    ((p ≫ h) ⊗ₘ 𝟙 Yo) ≫ ((h' ⊗ₘ t) ≫ b ≫ (f ⊗ₘ h)) =
      ((A ◁ 𝟙 Yo) ≫ (A ◁ t) ≫ ((p ▷ B) ≫ b) ≫ (f ▷ A)) ≫ (𝟙 Yo ⊗ₘ (p ≫ h)) := by
  have e1 : ((p ≫ h) ⊗ₘ 𝟙 Yo) ≫ (h' ⊗ₘ t) = p ⊗ₘ t := by
    rw [tensorHom_comp_tensorHom, Category.assoc, hh, Category.comp_id, Category.id_comp]
  have e2 : (A ◁ t) ≫ (p ▷ B) = p ⊗ₘ t := (tensorHom_def' p t).symm
  have e3 : (f ▷ A) ≫ (𝟙 Yo ⊗ₘ (p ≫ h)) = (B ◁ p) ≫ (f ⊗ₘ h) := by
    rw [whiskerRight_comp_tensorHom, Category.comp_id, whiskerLeft_comp_tensorHom]
  have e4 : (p ⊗ₘ t) ≫ (p ▷ B) = p ⊗ₘ t := by rw [tensorHom_comp_whiskerRight, hp]
  rw [reassoc_of% e1, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e2, e3, ← reassoc_of% hb, reassoc_of% e4]

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] to_ext_component_additive CompactOpening.inclusionMonoidal

/-- The tensor comparison of the second component functor is the identity. -/
theorem toComponent₂_μ_eq (χ : K.ComponentDatum) (Y Z : χ.ext.Opened₂) :
    Functor.LaxMonoidal.μ (toComponent₂ χ) Y Z = 𝟙 _ := rfl

/-- The oplax tensor comparison of the second component functor is the identity. -/
theorem toComponent₂_δ_eq (χ : K.ComponentDatum) (Y Z : χ.ext.Opened₂) :
    Functor.OplaxMonoidal.δ (toComponent₂ χ) Y Z = 𝟙 _ := rfl

/-- **The braiding of a unit component between the components of two ranges, read with the extras**, is the
reading of the braiding of the ranges. -/
theorem braidQ₂_ranges (χ : K.ComponentDatum) (X₀ Y₀ : Φ.Ranges) :
    braidQ₂ ((toComponent χ).obj X₀) ((toComponent χ).obj Y₀) =
      inComponent₂ χ ((rangeInclusion χ.ext.E χ.ext.t Φ).map (β_ X₀ Y₀).hom) :=
  toExtComponent_inComponent (β_ X₀ Y₀).hom

/-- The tensor comparison of the second component functor followed by the image of an arrow is the
    image of the arrow. -/
theorem toComponent₂_μIso_hom_comp (χ : K.ComponentDatum) {Y Y' Z : χ.ext.Opened₂} (g : Y ⊗ Y' ⟶ Z) :
    (Functor.Monoidal.μIso (toComponent₂ χ) Y Y').hom ≫ (toComponent₂ χ).map g = (toComponent₂ χ).map g := by
  rw [Functor.Monoidal.μIso_hom, toComponent₂_μ_eq]
  erw [Category.id_comp]

/-- The image of an arrow followed by the inverse tensor comparison of the second component functor
    is the image of the arrow. -/
theorem toComponent₂_map_comp_μIso_inv (χ : K.ComponentDatum) {Y Y' Z : χ.ext.Opened₂} (g : Z ⟶ Y ⊗ Y') :
    (toComponent₂ χ).map g ≫ (Functor.Monoidal.μIso (toComponent₂ χ) Y Y').inv = (toComponent₂ χ).map g := by
  rw [Functor.Monoidal.μIso_inv, toComponent₂_δ_eq]
  erw [Category.comp_id]

/-- The image under the second inclusion of an arrow into a tensor product, followed by the inverse
    comparison, is computed factorwise. -/
theorem Extension.ι₂_map_comp_μIso_inv (X : K.Extension) {Y Y' Z : X.Ambient} (g : Z ⟶ Y ⊗ Y') :
    (Extension.ι₂ X).map g ≫ (Functor.Monoidal.μIso (Extension.ι₂ X) Y Y').inv = (Extension.ι₂ X).map g := by
  rw [Functor.Monoidal.μIso_inv, Extension.ι₂_δ]
  erw [Category.comp_id]

/-- The second component inclusion carries a threefold composite to the composite of the images. -/
theorem inComponent₂_comp₃ (χ : K.ComponentDatum) {X Y Z V : χ.ext.Ambient} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ V) :
    inComponent₂ χ (a ≫ b ≫ c) = inComponent₂ χ a ≫ inComponent₂ χ b ≫ inComponent₂ χ c := by
  rw [inComponent₂_comp, inComponent₂_comp]

/-- Passing an isomorphism to the second component gives an isomorphism. -/
theorem inComponent₂_hom_inv (χ : K.ComponentDatum) {X Y : χ.ext.Ambient} (e : X ≅ Y) :
    inComponent₂ χ e.hom ≫ inComponent₂ χ e.inv = 𝟙 _ := by
  rw [← inComponent₂_comp, Iso.hom_inv_id, inComponent₂_id]

set_option maxHeartbeats 400000 in
/-- **A read crossing in the component with the extras is the image of the read crossing in the ranges with the
extras**: the comparisons of the inclusion into the extended opening and of the projection onto the component are
identities. -/
theorem readingToComponent₂_cross (χ : K.ComponentDatum) (D₁ : LetterDuals F₁) {L : Type} {A : Alphabet L}
    (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)) A) {U V : Word L}
    (g : A.homSpan (.tensor U V) (.tensor V U)) :
    ((readingToComponent₂ χ D₁ R).e U V).inv ≫ (readingToComponent₂ χ D₁ R).G g ≫
        ((readingToComponent₂ χ D₁ R).e V U).hom =
      (toComponent₂ χ).map ((Extension.ι₂ χ.ext).map (R.e U V).inv) ≫
        (toComponent₂ χ).map ((Extension.ι₂ χ.ext).map (R.G g)) ≫
          (toComponent₂ χ).map ((Extension.ι₂ χ.ext).map (R.e V U).hom) := by
  have hAB := (toComponent₂_μIso_hom_comp χ ((Functor.Monoidal.μIso (Extension.ι₂ χ.ext) (R.w U) (R.w V)).hom ≫
    (Extension.ι₂ χ.ext).map (R.e U V).inv)).trans
      (congrArg (toComponent₂ χ).map (Extension.ι₂_μIso_comp χ.ext (R.e U V).inv))
  have hDE := (toComponent₂_map_comp_μIso_inv χ ((Extension.ι₂ χ.ext).map (R.e V U).hom ≫
    (Functor.Monoidal.μIso (Extension.ι₂ χ.ext) (R.w V) (R.w U)).inv)).trans
      (congrArg (toComponent₂ χ).map (Extension.ι₂_map_comp_μIso_inv χ.ext (R.e V U).hom))
  change ((Functor.Monoidal.μIso (toComponent₂ χ) _ _).hom ≫ (toComponent₂ χ).map
      ((Functor.Monoidal.μIso (Extension.ι₂ χ.ext) _ _).hom ≫ (Extension.ι₂ χ.ext).map (R.e U V).inv)) ≫
    (toComponent₂ χ).map ((Extension.ι₂ χ.ext).map (R.G g)) ≫
    ((toComponent₂ χ).map ((Extension.ι₂ χ.ext).map (R.e V U).hom ≫
      (Functor.Monoidal.μIso (Extension.ι₂ χ.ext) _ _).inv) ≫ (Functor.Monoidal.μIso (toComponent₂ χ) _ _).inv) = _
  exact (congrArg (· ≫ _) hAB).trans (congrArg (_ ≫ _ ≫ ·) hDE)

/-- **The braiding of a range past the range of another, carried to the component with the extras**: a crossing in
the ranges with the extras that is the braiding of the range `X₀` past the word of `Y`, carried to `Ya` along an
isomorphism and to `Y` by the retraction onto its word, reads in the component with the extras as the braiding of
the unit component past the word, carried along the same maps. -/
theorem toComponent₂_crossForm (χ : K.ComponentDatum) {X₀ : Φ.Ranges} {Ya : χ.ext.Ambient}
    (sR : (rangeInclusion χ.ext.E χ.ext.t Φ).obj X₀ ≅ Ya) (Y : χ.ext.Ambient) :
    inComponent₂ χ
      ((sR.inv ⊗ₘ toExtWord Φ χ.ext.E χ.ext.t Y) ≫
        (Functor.Monoidal.μIso (rangeInclusion χ.ext.E χ.ext.t Φ) X₀ (strictWord Φ Y.obj.X.word)).hom ≫
        (rangeInclusion χ.ext.E χ.ext.t Φ).map (β_ X₀ (strictWord Φ Y.obj.X.word)).hom ≫
        (Functor.Monoidal.μIso (rangeInclusion χ.ext.E χ.ext.t Φ) (strictWord Φ Y.obj.X.word) X₀).inv ≫
        (fromExtWord Φ χ.ext.E χ.ext.t Y ⊗ₘ sR.hom)) =
      ((toComponent₂ χ).map ((Extension.ι₂ χ.ext).map sR.inv) ⊗ₘ toWordQ₂ (χ := χ) Y) ≫
        braidQ₂ ((toComponent χ).obj X₀) (wQ K χ Y.obj.X.word) ≫
        (fromWordQ₂ (χ := χ) Y ⊗ₘ (toComponent₂ χ).map ((Extension.ι₂ χ.ext).map sR.hom)) := by
  rw [braidQ₂_ranges, inComponent₂_comp, inComponent₂_comp, inComponent₂_comp, inComponent₂_comp]
  have hB : inComponent₂ χ (Functor.Monoidal.μIso (rangeInclusion χ.ext.E χ.ext.t Φ) X₀
      (strictWord Φ Y.obj.X.word)).hom = 𝟙 _ := by
    show inComponent₂ χ (𝟙 _) = 𝟙 _
    exact inComponent₂_id _
  have hD : inComponent₂ χ (Functor.Monoidal.μIso (rangeInclusion χ.ext.E χ.ext.t Φ)
      (strictWord Φ Y.obj.X.word) X₀).inv = 𝟙 _ := by
    show inComponent₂ χ (𝟙 _) = 𝟙 _
    exact inComponent₂_id _
  rw [hB, hD]
  erw [Category.id_comp, Category.id_comp]
  rw [inComponent₂_tensor, inComponent₂_tensor]
  rfl

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
