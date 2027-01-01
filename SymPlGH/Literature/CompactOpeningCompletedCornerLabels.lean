module

public import SymPlGH.Literature.CompactOpeningCompletedCorners
public import SymPlGH.Literature.CompactOpeningCompletedProjectionEquivalence
public import SymPlGH.Literature.CompactOpeningStructuralPointedAssembly
public import SymPlGH.Literature.CompactOpeningCompletedCutGroupoid

/-!
# Structural labels in the completed full palette

An algebraic label may be a summand of an object of the palette. The
finite resolution of every algebraic object survives completion and
restricts to every projection corner of the completed palette. The
equivalence with projection corners transports the actual invertible
representatives and their monoidal isomorphisms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ComplexDagger

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

section CornerNorm

variable {d : ComplexDagger C} (N : CStarNorm d)
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cornerNormKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ

/-- The inherited Hom norm on the completed palette with its projection objects. -/
def completedProjectionNorm : CStarNorm (DaggerKaroubi.dagger N.dagger) :=
  DaggerKaroubi.norm N.dagger N.completedNorm

end CornerNorm

section CompletedResolutions

variable {d : ComplexDagger C} (N : CStarNorm d)
  {A : Type w} (L : A → Karoubi C)

local notation "I" => IdempotentCompletion.liftFunctor N.toCompleted

/-- The resolutions of the ordinary objects extend to all corners
after completion, including corners defined by completed morphisms. -/
theorem finiteResolution_completedKaroubi
    (resolves : ∀ X : C, FiniteResolution L ((toKaroubi C).obj X))
    (W : Karoubi N.Completed) : FiniteResolution ((I).obj ∘ L) W := by
  let : (I).Additive := karoubi_lift_additive N.toCompleted
  let X : C := W.X
  let Y := (I).obj ((toKaroubi C).obj X)
  let e : Y ≅ (toKaroubi N.Completed).obj W.X := IdempotentCompletion.cornerIso (Iso.refl W.X) (by
    change N.toCompleted.map (𝟙 X) ≫ 𝟙 W.X = 𝟙 W.X ≫ 𝟙 W.X
    rw [N.toCompleted.map_id]
    rfl)
  exact ((resolves X).map (I)).ofRetract (W.decompId_i ≫ e.inv) (e.hom ≫ W.decompId_p)
    (by simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Karoubi.decompId])

end CompletedResolutions

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance cornerLabelsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cornerLabelsCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cornerLabelsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cornerLabelsKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cornerLabelsKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cornerLabelsKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cornerLabelsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance cornerLabelsKaroubiSourceLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance cornerLabelsKaroubiSourceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cornerLabelsProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "P" => DaggerKaroubi N.dagger

local notation "M" => completedProjectionNorm N

/-- The completed projection norm is contractive for tensor products. -/
theorem completedProjectionNorm_tensorContractive : (M).TensorContractive :=
  DaggerKaroubi.norm_tensorContractive (CStarNorm.monoidalDaggerCompleted D N T)
    (CStarNorm.completedNorm N) (CStarNorm.completedNorm_tensorContractive N)

/-- The tensor product on `M` does not increase norms. -/
local instance cornerLabelsProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N

/-- The monoidal structure on `(M).Completed`. -/
local instance cornerLabelsProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cornerLabelsProjectionTensor D N)

local notation "I" => IdempotentCompletion.liftFunctor N.toCompleted
local notation "E" => N.completedProjectionEquivalence

/-- Carry an algebraic Karoubi object into the completed projection palette. -/
def completedProjectionFunctor : Karoubi C ⥤ (M).Completed :=
  (I) ⋙ (E).inverse ⋙ (M).toCompleted

/-- The functor on projections carries the unit and the tensor product. -/
@[instance_reducible]
def completedProjectionFunctorMonoidal : (completedProjectionFunctor D N).Monoidal := by
  letI := N.monoidalToCompleted T
  letI := IdempotentCompletion.liftFunctorMonoidal N.toCompleted
  letI := CStarNorm.completedProjectionEquivalenceInverseMonoidal D N
  letI := (M).monoidalToCompleted (cornerLabelsProjectionTensor D N)
  exact inferInstanceAs (((I) ⋙ (E).inverse ⋙ (M).toCompleted).Monoidal)

/-- A nonzero source unit supplies a point at which the completed
projection palette can be cut. -/
theorem completedProjectionSpectrum_nonempty (live : 𝟙 (𝟙_ C) ≠ 0) :
    Nonempty (completedUnitSpectrum (M)) := by
  have liveCompleted : 𝟙 (𝟙_ N.Completed) ≠ 0 := by
    intro h
    apply live
    apply N.toCompleted.map_injective
    rw [N.toCompleted.map_id, N.toCompleted.map_zero]
    exact h
  have liveProjection : 𝟙 (𝟙_ P) ≠ 0 := by
    intro h
    exact liveCompleted (congrArg (DaggerKaroubi.underlying N.dagger) h)
  have liveUnit : (1 : End (𝟙_ (M).Completed)) ≠ 0 := by
    intro h
    apply liveProjection
    have read : 𝟙 (𝟙_ (M).Completed) = 0 := congrArg End.asHom h
    apply (M).toCompleted.map_injective
    rw [(M).toCompleted.map_id, (M).toCompleted.map_zero]
    exact read
  let : Nontrivial (End (𝟙_ (M).Completed)) := nontrivial_of_ne _ _ liveUnit
  let := completedUnitAlgebra (M)
  exact inferInstance

variable {A : Type w} [Group A] (L : PointCutLabels (Karoubi C) A)

local notation "F" => completedProjectionFunctor D N

/-- The same labels on the full completed palette, with their actual
unit, inverse and product isomorphisms. -/
def completedProjectionLabels : PointCutLabels (M).Completed A := by
  letI := completedProjectionFunctorMonoidal D N
  exact
    { obj := fun a => (F).obj (L.obj a)
      inverse := fun a => (L.inverse a).map (F)
      unitIso := (F).mapIso L.unitIso ≪≫ (Functor.Monoidal.εIso (F)).symm
      tensorIso := fun a b => Functor.Monoidal.μIso (F) _ _ ≪≫ (F).mapIso (L.tensorIso a b) }

/-- Every object resolved in the algebraic palette is resolved by
these labels after adjoining all completed projection corners. -/
theorem completedProjectionLabels_resolve
    (resolves : ∀ X : C, FiniteResolution L.obj ((toKaroubi C).obj X)) :
    HasFiniteLabelResolutions (M) (completedProjectionLabels D N L).obj := by
  let : (E).inverse.Additive := CStarNorm.completedProjectionEquivalence_inverseAdditive N
  apply hasFiniteLabelResolutions_of_algebraic
  intro X
  have h := (finiteResolution_completedKaroubi N L.obj resolves ((E).functor.obj X)).map (E).inverse
  let e := (E).unitIso.app X
  exact h.ofRetract e.hom e.inv e.hom_inv_id

/-- The projection palette carries the completed monoidal dagger. -/
def completedProjectionDagger : MonoidalDagger (M).Completed :=
  CStarNorm.monoidalDaggerCompleted (DaggerKaroubi.monoidalDagger (DC))
    (M) (cornerLabelsProjectionTensor D N)

/-- The completed projection dagger is the complex dagger. -/
theorem completedProjectionDagger_toComplexDagger :
    (completedProjectionDagger D N).toComplexDagger = (M).dagger := rfl

end SymPlGH.CompactOpening
