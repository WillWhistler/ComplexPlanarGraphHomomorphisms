module

public import SymPlGH.Evaluation.Symmetric.ComponentStrict
public import SymPlGH.Evaluation.Symmetric.CodePalette
public import SymPlGH.Core.IdempotentCompletionFunctorMonoidal

/-!
# The palette inside the palette with the extras

See Lemma 17.16 (a larger category `𝒞` contains `𝒟`). The palette
of a unit component (`UnitPalette χ`, the projection completion of the component) maps into the
palette with the extras (`UnitPalette₂ χ`, the projection completion of the component with the
extras) by the projection completion of the reading `toExtComponent χ` (`paletteInclusion`). The
reading is strict monoidal (`toExtComponentMonoidal`) and commutes with the daggers
(`toExtComponent_adjoint`), so the inclusion of palettes is monoidal, additive, linear, faithful
and commutes with the daggers (`paletteInclusionLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
  IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (χ : K.ComponentDatum)

/-- (i) **The palette with the extras**: the projection completion of the component with the
extras. -/
abbrev UnitPalette₂ : Type := DaggerKaroubi (component₂Dagger χ).toComplexDagger

/-- The projections of the second component form a monoidal subcategory. -/
theorem palette₂ProjectionMonoidal :
    (projectionProperty (component₂Dagger χ).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (component₂Dagger χ)

attribute [local instance] palette₂ProjectionMonoidal

/-- The monoidal dagger of the palette with the extras. -/
abbrev paletteDagger₂ : MonoidalDagger (UnitPalette₂ χ) :=
  DaggerKaroubi.monoidalDagger (component₂Dagger χ)

/-- The reading of a unit component with the extras commutes with the daggers. -/
theorem toExtComponent_adjoint {X Y : K.Component χ} (f : X ⟶ Y) :
    (toExtComponent χ).map ((K.componentDagger χ).adjoint f) =
      (component₂Dagger χ).adjoint ((toExtComponent χ).map f) := by
  obtain ⟨g, rfl⟩ := toComponent_map_surjective χ f
  exact toExtended_adjoint χ g

/-- **The reading of a unit component with the extras is strict monoidal.** -/
@[instance_reducible]
def toExtComponentMonoidal : (toExtComponent χ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => by
        erw [Category.id_comp, Category.comp_id]
        exact (toExtComponent_whiskerRight χ f Z).symm
      μIso_hom_natural_right := fun Z f => by
        erw [Category.id_comp, Category.comp_id]
        exact (toExtComponent_whiskerLeft χ Z f).symm
      associativity := fun X Y Z => by
        erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
        exact toExtComponent_associator_hom χ X Y Z
      left_unitality := fun X => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        exact (toExtComponent_leftUnitor_hom χ X).symm
      right_unitality := fun X => by
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact (toExtComponent_rightUnitor_hom χ X).symm }

attribute [local instance] toExtComponentMonoidal IdempotentCompletion.liftFunctorMonoidal
  to_component_additive to_component_linear to_extended_additive to_extended_linear

/-- The projection completion of the reading, into the idempotent completion. -/
abbrev paletteKaroubi : UnitPalette χ ⥤ Karoubi (Component₂ χ) :=
  (projectionProperty (K.componentDagger χ).toComplexDagger).ι ⋙
    IdempotentCompletion.liftFunctor (toExtComponent χ)

/-- Each palette object satisfies the projection property in the projection completion of the
    second component. -/
theorem paletteKaroubi_projection (X : UnitPalette χ) :
    projectionProperty (component₂Dagger χ).toComplexDagger ((paletteKaroubi χ).obj X) := by
  change (component₂Dagger χ).adjoint ((toExtComponent χ).map X.obj.p) = (toExtComponent χ).map X.obj.p
  rw [← toExtComponent_adjoint]
  exact congrArg (toExtComponent χ).map X.property

/-- (d) **The palette inside the palette with the extras**: the projection completion of the
reading `toExtComponent χ`. -/
def paletteInclusion : UnitPalette χ ⥤ UnitPalette₂ χ :=
  (projectionProperty (component₂Dagger χ).toComplexDagger).lift (paletteKaroubi χ)
    (paletteKaroubi_projection χ)

/-- **The inclusion of palettes is monoidal.** -/
@[instance_reducible]
def paletteInclusionMonoidal : (paletteInclusion χ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (projectionProperty (component₂Dagger χ).toComplexDagger).isoMk
        (Functor.Monoidal.εIso (paletteKaroubi χ))
      μIso := fun X Y => (projectionProperty (component₂Dagger χ).toComplexDagger).isoMk
        (Functor.Monoidal.μIso (paletteKaroubi χ) X Y)
      μIso_hom_natural_left := fun f Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_left (paletteKaroubi χ) f Z)
      μIso_hom_natural_right := fun Z f => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_right (paletteKaroubi χ) Z f)
      associativity := fun X Y Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.associativity (paletteKaroubi χ) X Y Z)
      left_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.left_unitality (paletteKaroubi χ) X)
      right_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.right_unitality (paletteKaroubi χ) X) }


private theorem toExtComponent_map_add' {A B : K.Opened₁} (f g : A ⟶ B) :
    (toExtComponent χ).map ((toComponent χ).map f + (toComponent χ).map g) =
      (toExtComponent χ).map ((toComponent χ).map f) + (toExtComponent χ).map ((toComponent χ).map g) := by
  rw [← Functor.map_add]
  exact (toExtended χ).map_add (f := f) (g := g)

private theorem toExtComponent_map_smul' {A B : K.Opened₁} (c : ℂ) (f : A ⟶ B) :
    (toExtComponent χ).map (c • (toComponent χ).map f) = c • (toExtComponent χ).map ((toComponent χ).map f) := by
  rw [← Functor.map_smul]
  exact (toExtended χ).map_smul c f

/-- The functor to the extended component is additive. -/
theorem toExtComponent_map_add {X Y : K.Component χ} (f g : X ⟶ Y) :
    (toExtComponent χ).map (f + g) = (toExtComponent χ).map f + (toExtComponent χ).map g := by
  obtain ⟨f', rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) f
  obtain ⟨g', rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) g
  exact toExtComponent_map_add' χ f' g'

/-- The functor to the extended component is homogeneous. -/
theorem toExtComponent_map_smul {X Y : K.Component χ} (c : ℂ) (f : X ⟶ Y) :
    (toExtComponent χ).map (c • f) = c • (toExtComponent χ).map f := by
  obtain ⟨f', rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) f
  exact toExtComponent_map_smul' χ c f'

/-- `paletteInclusion χ` is an additive functor. -/
instance paletteInclusionAdditive : (paletteInclusion χ).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (toExtComponent_map_add χ _ _))

/-- `paletteInclusion χ` is a `ℂ`-linear functor. -/
instance paletteInclusionLinear : (paletteInclusion χ).Linear ℂ where
  map_smul {_ _} _ c := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (toExtComponent_map_smul χ c _))

/-- The palette inclusion preserves adjoints. -/
theorem paletteInclusion_map_adjoint {X Y : UnitPalette χ} (f : X ⟶ Y) :
    (paletteInclusion χ).map ((paletteDagger (χ := χ)).adjoint f) =
      (paletteDagger₂ χ).adjoint ((paletteInclusion χ).map f) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (toExtComponent_adjoint χ _))

/-- **The proof obligations of the inclusion of palettes** (Lemma 17.16, a larger category containing `𝒟`): it is
monoidal, additive, linear, faithful and commutes with the daggers. -/
structure PaletteInclusionLaws where
  monoidal : (paletteInclusion χ).Monoidal
  additive : (paletteInclusion χ).Additive
  linear : (paletteInclusion χ).Linear ℂ
  faithful : (paletteInclusion χ).Faithful
  map_adjoint : ∀ {X Y : UnitPalette χ} (f : X ⟶ Y),
    (paletteInclusion χ).map ((paletteDagger (χ := χ)).adjoint f) =
      (paletteDagger₂ χ).adjoint ((paletteInclusion χ).map f)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
