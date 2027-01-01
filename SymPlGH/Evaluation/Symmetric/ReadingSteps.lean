module

public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Literature.CompactOpeningDaggerStructure
public import SymPlGH.Core.IdempotentCompletionInclusionMonoidal

/-!
# Readings along the projection completion, the norm completion and the opening

Lemma 17.16: the reading of the palette in the pointed cut
category passes through the opening of the palette, its completion in the C⋆ norm, the projection
completion and the orbit quotient. This file supplies three of these steps for a reading whose nonzero
maps generate the unit (`GeneratedReading.UnitDetects`), each into a category with a nonzero unit:

* `GeneratedReading.toProjections`: along the inclusion `projectionIncl D` of a category into its
  projection completion (an object with the identity projection), which is strict monoidal and
  commutes with the daggers;
* `GeneratedReading.toNormCompleted`: along the inclusion into the completion of the Hom spaces in a
  tensor-contractive C⋆ norm, strict monoidal with the extended dagger;
* `GeneratedReading.toOpening`: along the inclusion of trivial-sector representatives into the opening
  of a central functor with a dagger fibre and unitary passages (Section 17), strict monoidal with the
  descended dagger.

Each step keeps the property that nonzero read maps generate the unit (`..._unitDetects`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v uS vS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)
variable {L : Type} {A : Alphabet L}

section Projections

/-- The monoidal structure on `Karoubi C`. -/
local instance readingStepsKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance readingStepsKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance readingStepsKaroubiPreadditive : MonoidalPreadditive (Karoubi C) :=
  CompactOpening.karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance readingStepsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi C) :=
  CompactOpening.karoubi_monoidal_linear
/-- `toKaroubi C` is a monoidal functor. -/
local instance readingStepsInclude : (toKaroubi C).Monoidal := IdempotentCompletion.includeMonoidal

/-- **The inclusion of a category into its projection completion**: an object with its identity
projection. -/
def projectionIncl : C ⥤ DaggerKaroubi D.toComplexDagger :=
  (projectionProperty D.toComplexDagger).lift (toKaroubi C) (fun X => D.adjoint_id X)

/-- **The inclusion into the projection completion is strict monoidal.** -/
@[instance_reducible]
def projectionInclMonoidal : (projectionIncl D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (projectionProperty D.toComplexDagger).isoMk (Functor.Monoidal.εIso (toKaroubi C))
      μIso := fun X Y => (projectionProperty D.toComplexDagger).isoMk (Functor.Monoidal.μIso (toKaroubi C) X Y)
      μIso_hom_natural_left := fun f Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_left (toKaroubi C) f Z)
      μIso_hom_natural_right := fun Z f => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_right (toKaroubi C) Z f)
      associativity := fun X Y Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.associativity (toKaroubi C) X Y Z)
      left_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.left_unitality (toKaroubi C) X)
      right_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.right_unitality (toKaroubi C) X) }

attribute [local instance] projectionInclMonoidal

/-- `projectionIncl D` is an additive functor. -/
instance projectionInclAdditive : (projectionIncl D).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- `projectionIncl D` is a `ℂ`-linear functor. -/
instance projectionInclLinear : (projectionIncl D).Linear ℂ where
  map_smul {_ _} _ _ := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The projection inclusion preserves adjoints. -/
theorem projectionIncl_map_adjoint {X Y : C} (f : X ⟶ Y) :
    (projectionIncl D).map (D.adjoint f) = (DaggerKaroubi.monoidalDagger D).adjoint ((projectionIncl D).map f) :=
  DaggerKaroubi.underlying_injective _ rfl

/-- The tensor comparisons of the inclusion into the projection completion are unitary. -/
theorem projectionIncl_μIso_unitary (X Y : C) :
    (DaggerKaroubi.monoidalDagger D).adjoint (Functor.Monoidal.μIso (projectionIncl D) X Y).hom =
      (Functor.Monoidal.μIso (projectionIncl D) X Y).inv := by
  apply DaggerKaroubi.underlying_injective
  change D.adjoint (IdempotentCompletion.includeTensorIso X Y).hom.f =
    (IdempotentCompletion.includeTensorIso X Y).inv.f
  rw [IdempotentCompletion.includeTensorIso_hom_f, IdempotentCompletion.includeTensorIso_inv_f]
  exact D.adjoint_id _

/-- The unit comparison of the inclusion into the projection completion is unitary. -/
theorem projectionIncl_εIso_unitary :
    (DaggerKaroubi.monoidalDagger D).adjoint (Functor.Monoidal.εIso (projectionIncl D)).hom =
      (Functor.Monoidal.εIso (projectionIncl D)).inv := by
  apply DaggerKaroubi.underlying_injective
  change D.adjoint (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
  exact D.adjoint_id _

/-- **The inclusion into the projection completion is a dagger tensor functor.** -/
theorem projectionIncl_daggerTensor :
    DaggerTensorFunctor D (DaggerKaroubi.monoidalDagger D) (projectionIncl D) :=
  ⟨projectionIncl_map_adjoint D, projectionIncl_μIso_unitary D, projectionIncl_εIso_unitary D⟩

variable {D}

/-- **A reading followed by the inclusion into the projection completion.** -/
def GeneratedReading.toProjections (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ (DaggerKaroubi D.toComplexDagger)) ≠ 0) :
    GeneratedReading (DaggerKaroubi.monoidalDagger D) A := by
  refine R.comp (projectionIncl D) ?_ ?_ ?_ ?_
  · intro X Y f
    exact projectionIncl_map_adjoint D f
  · exact projectionIncl_μIso_unitary D
  · exact projectionIncl_εIso_unitary D
  · intro X Y f h
    exact GeneratedReading.faithful_of_unitDetects hR (projectionIncl D) live f h

/-- The reading in the projection completion detects the unit. -/
theorem GeneratedReading.toProjections_unitDetects (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ (DaggerKaroubi D.toComplexDagger)) ≠ 0) : (R.toProjections hR live).UnitDetects :=
  fun f hf => GeneratedReading.unitInIdeal_map hR (projectionIncl D) f hf

end Projections

section NormCompleted

variable {D}

variable (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance readingStepsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance readingStepsCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance readingStepsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `N.toCompleted` is a monoidal functor. -/
local instance readingStepsToCompleted : N.toCompleted.Monoidal := N.monoidalToCompleted T

/-- The inclusion into the norm completion commutes with adjoints. -/
theorem toCompleted_map_adjoint {X Y : C} (f : X ⟶ Y) :
    N.toCompleted.map (D.adjoint f) = (CStarNorm.monoidalDaggerCompleted D N T).adjoint (N.toCompleted.map f) :=
  (N.completedAdjoint_embed f).symm

/-- The tensor comparisons of the inclusion into the norm completion are unitary. -/
theorem toCompleted_μIso_unitary (X Y : C) :
    (CStarNorm.monoidalDaggerCompleted D N T).adjoint (Functor.Monoidal.μIso N.toCompleted X Y).hom =
      (Functor.Monoidal.μIso N.toCompleted X Y).inv :=
  (CStarNorm.monoidalDaggerCompleted D N T).adjoint_id _

/-- The unit comparison of the inclusion into the norm completion is unitary. -/
theorem toCompleted_εIso_unitary :
    (CStarNorm.monoidalDaggerCompleted D N T).adjoint (Functor.Monoidal.εIso N.toCompleted).hom =
      (Functor.Monoidal.εIso N.toCompleted).inv :=
  (CStarNorm.monoidalDaggerCompleted D N T).adjoint_id _

/-- **The inclusion into the norm completion is a dagger tensor functor.** -/
theorem toCompleted_daggerTensor :
    DaggerTensorFunctor D (CStarNorm.monoidalDaggerCompleted D N T) N.toCompleted :=
  ⟨toCompleted_map_adjoint N, toCompleted_μIso_unitary N, toCompleted_εIso_unitary N⟩

/-- **A reading followed by the completion of the Hom spaces in a C⋆ norm.** -/
def GeneratedReading.toNormCompleted (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ N.Completed) ≠ 0) : GeneratedReading (CStarNorm.monoidalDaggerCompleted D N T) A := by
  refine R.comp N.toCompleted ?_ ?_ ?_ ?_
  · intro X Y f
    exact toCompleted_map_adjoint N f
  · exact toCompleted_μIso_unitary N
  · exact toCompleted_εIso_unitary N
  · intro X Y f h
    exact GeneratedReading.faithful_of_unitDetects hR N.toCompleted live f h

/-- The reading in the norm completion detects the unit. -/
theorem GeneratedReading.toNormCompleted_unitDetects (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ N.Completed) ≠ 0) : (R.toNormCompleted N hR live).UnitDetects :=
  fun f hf => GeneratedReading.unitInIdeal_map hR N.toCompleted f hf

end NormCompleted

section Opening

variable {D}

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S] {dS : MonoidalDagger S}
  {J : S ⥤ Center C} [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (K : DaggerFibre dS D (centralImage J) F)
  (passageUnitary : ∀ (X : S) (Y : C), D.adjoint (centralPassage J X Y).hom = (centralPassage J X Y).inv)

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance readingStepsOpenedMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F
/-- The tensor product on `Opened (centralImage J) F` is additive in each variable. -/
local instance readingStepsOpenedPreadditive : MonoidalPreadditive (Opened (centralImage J) F) :=
  monoidal_opened_preadditive J F
/-- The tensor product on `Opened (centralImage J) F` is `ℂ`-linear in each variable. -/
local instance readingStepsOpenedLinear : MonoidalLinear ℂ (Opened (centralImage J) F) :=
  monoidal_opened_linear J F
/-- `inclusion (centralImage J) F` is a monoidal functor. -/
local instance readingStepsInclusion : (inclusion (centralImage J) F).Monoidal := inclusionMonoidal J F

/-- The opening inclusion preserves adjoints. -/
theorem openingInclusion_map_adjoint {X Y : C} (f : X ⟶ Y) :
    (inclusion (centralImage J) F).map (D.adjoint f) =
      (daggerMonoidalOpened K passageUnitary).adjoint ((inclusion (centralImage J) F).map f) :=
  (K.daggerOpened_source f).symm

/-- The tensor comparisons of the opening inclusion are unitary. -/
theorem openingInclusion_μIso_unitary (X Y : C) :
    (daggerMonoidalOpened K passageUnitary).adjoint (Functor.Monoidal.μIso (inclusion (centralImage J) F) X Y).hom =
      (Functor.Monoidal.μIso (inclusion (centralImage J) F) X Y).inv :=
  (daggerMonoidalOpened K passageUnitary).adjoint_id _

/-- The unit comparison of the opening inclusion is unitary. -/
theorem openingInclusion_εIso_unitary :
    (daggerMonoidalOpened K passageUnitary).adjoint (Functor.Monoidal.εIso (inclusion (centralImage J) F)).hom =
      (Functor.Monoidal.εIso (inclusion (centralImage J) F)).inv :=
  (daggerMonoidalOpened K passageUnitary).adjoint_id _

/-- **The inclusion into the opening is a dagger tensor functor.** -/
theorem openingInclusion_daggerTensor :
    DaggerTensorFunctor D (daggerMonoidalOpened K passageUnitary) (inclusion (centralImage J) F) :=
  ⟨openingInclusion_map_adjoint K passageUnitary, openingInclusion_μIso_unitary K passageUnitary,
    openingInclusion_εIso_unitary K passageUnitary⟩

/-- **A reading followed by the inclusion of trivial-sector representatives into the opening.** -/
def GeneratedReading.toOpening (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ (Opened (centralImage J) F)) ≠ 0) :
    GeneratedReading (daggerMonoidalOpened K passageUnitary) A := by
  refine R.comp (inclusion (centralImage J) F) ?_ ?_ ?_ ?_
  · intro X Y f
    exact openingInclusion_map_adjoint K passageUnitary f
  · exact openingInclusion_μIso_unitary K passageUnitary
  · exact openingInclusion_εIso_unitary K passageUnitary
  · intro X Y f h
    exact GeneratedReading.faithful_of_unitDetects hR (inclusion (centralImage J) F) live f h

/-- The reading in the opening detects the unit. -/
theorem GeneratedReading.toOpening_unitDetects (R : GeneratedReading D A) (hR : R.UnitDetects)
    (live : 𝟙 (𝟙_ (Opened (centralImage J) F)) ≠ 0) : (R.toOpening K passageUnitary hR live).UnitDetects :=
  fun f hf => GeneratedReading.unitInIdeal_map hR (inclusion (centralImage J) F) f hf

end Opening

end SymPlGH.Evaluation.Symmetric
