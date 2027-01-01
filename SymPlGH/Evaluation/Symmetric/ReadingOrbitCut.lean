module

public import SymPlGH.Evaluation.Symmetric.CompletedOrbitInstances
public import SymPlGH.Evaluation.Symmetric.ReadingOrbit

/-!
# A reading in the palette, read in the pointed cut category of a selected orbit

See Lemma 17.16 and Section 17. Let `P` be a palette with a monoidal dagger, opened along a
central functor `J'` with a dagger fibre `K` and unitary passages, let `N` be a tensor-contractive C⋆
norm on the opening, `M` the inherited norm on the projections of its completion, and `S` a selected
orbit of the completion in `M`. A reading of generated maps in the palette whose nonzero read maps
generate the unit is a reading in the pointed cut category of `S` (`GeneratedReading.toOrbitCut`),
through the opening, the completion in `N`, the projections of the completion, the completion in `M`,
the orbit quotient and its projections. The unit of each of these categories is nonzero, since the unit
of the pointed cut category is (`orbitCut_unit_ne_zero`) and each step is monoidal and additive
(`unit_ne_zero_of_map`); so no step kills a read map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v uS vS w

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

/-- The monoidal structure on `Opened (centralImage J') F`. -/
local instance readingCutOpenedMonoidal : MonoidalCategory (Opened (centralImage J') F) := monoidalOpened J' F
/-- The tensor product on `Opened (centralImage J') F` is additive in each variable. -/
local instance readingCutOpenedPreadditive : MonoidalPreadditive (Opened (centralImage J') F) :=
  monoidal_opened_preadditive J' F
/-- The tensor product on `Opened (centralImage J') F` is `ℂ`-linear in each variable. -/
local instance readingCutOpenedLinear : MonoidalLinear ℂ (Opened (centralImage J') F) :=
  monoidal_opened_linear J' F
/-- `inclusion (centralImage J') F` is a monoidal functor. -/
local instance readingCutInclusion : (inclusion (centralImage J') F).Monoidal := inclusionMonoidal J' F

local notation "DO" => daggerMonoidalOpened K passageUnitary


/-- Dagger tensor functors compose, with every instance found by unification. -/
theorem daggerTensor_comp_of {Q₁ Q₂ Q₃ : Type*} {c₁ : Category Q₁} {p₁ : Preadditive Q₁} {l₁ : Linear ℂ Q₁}
    {m₁ : MonoidalCategory Q₁} {c₂ : Category Q₂} {p₂ : Preadditive Q₂} {l₂ : Linear ℂ Q₂}
    {m₂ : MonoidalCategory Q₂} {c₃ : Category Q₃} {p₃ : Preadditive Q₃} {l₃ : Linear ℂ Q₃}
    {m₃ : MonoidalCategory Q₃} {d₁ : MonoidalDagger Q₁} {d₂ : MonoidalDagger Q₂} {d₃ : MonoidalDagger Q₃}
    {Φ : Q₁ ⥤ Q₂} {Ψ : Q₂ ⥤ Q₃} {hΦ : Φ.Monoidal} {hΨ : Ψ.Monoidal} (h₁ : DaggerTensorFunctor d₁ d₂ Φ)
    (h₂ : DaggerTensorFunctor d₂ d₃ Ψ) : DaggerTensorFunctor d₁ d₃ (Φ ⋙ Ψ) :=
  h₁.comp h₂

/-- A dagger tensor functor from its three facts, with every instance found by unification. -/
theorem daggerTensor_of {Q₁ Q₂ : Type*} {c₁ : Category Q₁} {p₁ : Preadditive Q₁} {l₁ : Linear ℂ Q₁}
    {m₁ : MonoidalCategory Q₁} {c₂ : Category Q₂} {p₂ : Preadditive Q₂} {l₂ : Linear ℂ Q₂}
    {m₂ : MonoidalCategory Q₂} {d₁ : MonoidalDagger Q₁} {d₂ : MonoidalDagger Q₂} {Φ : Q₁ ⥤ Q₂}
    (hΦ : Φ.Monoidal)
    (map_adjoint : ∀ {X Y : Q₁} (f : X ⟶ Y), Φ.map (d₁.adjoint f) = d₂.adjoint (Φ.map f))
    (μ_unitary : ∀ X Y : Q₁, d₂.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
    (ε_unitary : d₂.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv) :
    DaggerTensorFunctor d₁ d₂ Φ :=
  ⟨map_adjoint, μ_unitary, ε_unitary⟩

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance readingCutCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance readingCutCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance readingCutCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `N.toCompleted` is a monoidal functor. -/
local instance readingCutToCompleted : N.toCompleted.Monoidal := N.monoidalToCompleted T

/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance readingCutNKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance readingCutNKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance readingCutNKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance readingCutNKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance readingCutProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- `projectionIncl (DC)` is a monoidal functor. -/
local instance readingCutProjectionIncl : (projectionIncl (DC)).Monoidal := projectionInclMonoidal (DC)
/-- The property `projectionProperty (DC).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance readingCutDCProjectionMonoidal : (projectionProperty (DC).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N

/-- The tensor product on `M` does not increase norms. -/
local instance readingCutProjectionContractive : (M).TensorContractive :=
  completedProjectionNorm_tensorContractive (DO) N
/-- The monoidal structure on `(M).Completed`. -/
local instance readingCutProjectionCompleted : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (readingCutProjectionContractive K passageUnitary N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance readingCutProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance readingCutProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear
/-- `(M).toCompleted` is a monoidal functor. -/
local instance readingCutProjectionToCompleted : (M).toCompleted.Monoidal :=
  (M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N)

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)
variable {L : Type} {A : Alphabet L}

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance readingCutResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance readingCutCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `CategoryTheory.Quotient (closedOrbitRel (J))`. -/
local instance readingCutQuotientMonoidal : MonoidalCategory (CategoryTheory.Quotient (closedOrbitRel (J))) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- `q` is a monoidal functor. -/
local instance readingCutQuotientProjection : (q).Monoidal :=
  completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

include S in
/-- The unit of the completion in the projection norm is nonzero. -/
theorem projectionCompleted_unit_ne_zero : 𝟙 (𝟙_ (M).Completed) ≠ 0 :=
  unit_ne_zero_of_map (q) (orbitQuotient_unit_ne_zero S)

include S in
/-- The unit of the projections of the completion is nonzero. -/
theorem completedProjections_unit_ne_zero : 𝟙 (𝟙_ (DaggerKaroubi N.dagger)) ≠ 0 :=
  unit_ne_zero_of_map (M).toCompleted (projectionCompleted_unit_ne_zero K passageUnitary N S)

include S in
/-- The unit of the completion of the opening is nonzero. -/
theorem openingCompleted_unit_ne_zero : 𝟙 (𝟙_ N.Completed) ≠ 0 :=
  unit_ne_zero_of_map (projectionIncl (DC)) (completedProjections_unit_ne_zero K passageUnitary N S)

include S in
/-- The unit of the opening is nonzero. -/
theorem opening_unit_ne_zero : 𝟙 (𝟙_ (Opened (centralImage J') F)) ≠ 0 :=
  unit_ne_zero_of_map N.toCompleted (openingCompleted_unit_ne_zero K passageUnitary N S)

local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (J))` is additive in each
    variable. -/
local instance readingCutQuotientPreadditive : MonoidalPreadditive (CategoryTheory.Quotient (closedOrbitRel (J))) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (J))` is `ℂ`-linear in each
    variable. -/
local instance readingCutQuotientLinear : MonoidalLinear ℂ (CategoryTheory.Quotient (closedOrbitRel (J))) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))`. -/
local instance readingCutKaroubiMonoidal : MonoidalCategory (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) := IdempotentCompletion.monoidal
/-- `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))` is a `ℂ`-linear category. -/
local instance readingCutKaroubiLinear : Linear ℂ (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))` is additive in
    each variable. -/
local instance readingCutKaroubiPreadditive : MonoidalPreadditive (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))` is `ℂ`-linear in
    each variable. -/
local instance readingCutKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (CategoryTheory.Quotient (closedOrbitRel (J)))) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance readingCutCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- The completion in the projection norm, as a monoidal functor out of the projections of the
completed opening. -/
abbrev projectionToCompletedMonoidal :
    Functor.Monoidal ((completedProjectionNorm N).toCompleted :
      DaggerKaroubi (DC).toComplexDagger ⥤ (completedProjectionNorm N).Completed) :=
  (completedProjectionNorm N).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N)

/-- **A reading in the projections of the completed opening, read in the completion in the projection
norm**, with nonzero read maps generating the unit. -/
def GeneratedReading.toProjectionCompletedStep (R : GeneratedReading (DaggerKaroubi.monoidalDagger (DC)) A)
    (hR : R.UnitDetects) (live : 𝟙 (𝟙_ (completedProjectionNorm N).Completed) ≠ 0) :
    {R' : GeneratedReading (completedProjectionDagger (daggerMonoidalOpened K passageUnitary) N) A //
      R'.UnitDetects} := by
  let Φ := (completedProjectionNorm N).toCompleted
  let hM : Φ.Monoidal := projectionToCompletedMonoidal K passageUnitary N
  let hA : Φ.Additive := inferInstance
  let hL : Φ.Linear ℂ := inferInstance
  have hz : ∀ {X Y : DaggerKaroubi N.dagger}, Φ.map (0 : X ⟶ Y) = 0 := fun {X Y} =>
    @Functor.map_zero _ _ _ _ _ _ Φ (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ Φ hA) X Y
  refine ⟨@GeneratedReading.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Φ hM hA hL ?_ ?_ ?_ ?_, ?_⟩
  · intro X Y f
    exact (CStarNorm.completedAdjoint_embed _ f).symm
  · intro X Y
    exact (completedProjectionDagger (daggerMonoidalOpened K passageUnitary) N).adjoint_id _
  · exact (completedProjectionDagger (daggerMonoidalOpened K passageUnitary) N).adjoint_id _
  · intro X Y f h
    by_contra hf
    exact (@UnitInIdeal.map _ _ _ _ _ _ Φ hM _ _ _ (hR f hf)).ne_zero live h
  · intro X Y f hf
    refine @UnitInIdeal.map _ _ _ _ _ _ Φ hM _ _ _ (hR f ?_)
    intro h0
    exact hf ((congrArg Φ.map h0).trans hz)

set_option maxHeartbeats 1600000 in
/-- **The reading in the completion in the projection norm**, with nonzero read maps generating the
unit. -/
def GeneratedReading.toProjectionCompletedDetecting (R : GeneratedReading paletteDagger A) (hR : R.UnitDetects) :
    {R' : GeneratedReading (completedProjectionDagger (daggerMonoidalOpened K passageUnitary) N) A //
      R'.UnitDetects} := by
  have l₁ := opening_unit_ne_zero K passageUnitary N S
  have l₂ := openingCompleted_unit_ne_zero K passageUnitary N S
  have l₃ := completedProjections_unit_ne_zero K passageUnitary N S
  have l₄ := projectionCompleted_unit_ne_zero K passageUnitary N S
  let R₁ := R.toOpening K passageUnitary hR l₁
  have h₁ : R₁.UnitDetects := R.toOpening_unitDetects K passageUnitary hR l₁
  let R₂ := R₁.toNormCompleted N h₁ l₂
  have h₂ : R₂.UnitDetects := R₁.toNormCompleted_unitDetects N h₁ l₂
  let R₃ := R₂.toProjections h₂ l₃
  have h₃ : R₃.UnitDetects := R₂.toProjections_unitDetects h₂ l₃
  exact R₃.toProjectionCompletedStep K passageUnitary N h₃ l₄

set_option maxHeartbeats 1600000 in
/-- **A reading in the palette, read in the pointed cut category of the selected orbit**, with nonzero
read maps generating the unit. -/
def GeneratedReading.toOrbitCutDetecting (R : GeneratedReading paletteDagger A) (hR : R.UnitDetects) :
    {R' : GeneratedReading (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) A // R'.UnitDetects} := by
  let P₄ := R.toProjectionCompletedDetecting K passageUnitary N S hR
  have e : (completedProjectionDagger (daggerMonoidalOpened K passageUnitary) N).toComplexDagger =
      S.dagger.toComplexDagger := S.dagger_eq.symm
  let R₅ : GeneratedReading S.dagger A := P₄.1.ofDagger e
  have h₅ : R₅.UnitDetects := GeneratedReading.ofDagger_unitDetects P₄.1 e P₄.2
  let R₆ := R₅.toOrbitCutOfCompleted S h₅
  have h₆ : R₆.UnitDetects := R₅.toOrbitCutOfCompleted_unitDetects S h₅
  exact ⟨R₆, h₆⟩

/-- **A reading in the palette, read in the pointed cut category of the selected orbit** (Lemma 17.16). -/
def GeneratedReading.toOrbitCut (R : GeneratedReading paletteDagger A) (hR : R.UnitDetects) :
    GeneratedReading (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) A :=
  (R.toOrbitCutDetecting K passageUnitary N S hR).1

/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance readingCutCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)

/-- **The functor from the palette to the pointed cut category of the selected orbit**: the opening,
the completion in `N`, the projections, the completion in `M`, the orbit quotient and its
projections. -/
def paletteOrbitCut : P ⥤ OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point :=
  inclusion (centralImage J') F ⋙ N.toCompleted ⋙ projectionIncl (DC) ⋙ (M).toCompleted ⋙ (q) ⋙
    projectionIncl (Dq)

/-- The functor to the pointed cut category is strong monoidal, with the composite comparisons. -/
@[instance_reducible]
def paletteOrbitCutMonoidal : (paletteOrbitCut K passageUnitary N S).Monoidal :=
  monoidalCompOf _ _ (inclusionMonoidal J' F) (monoidalCompOf _ _ (N.monoidalToCompleted T)
    (monoidalCompOf _ _ (projectionInclMonoidal (DC))
      (monoidalCompOf _ _ ((M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N))
        (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
          S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dq))))))

attribute [local instance] paletteOrbitCutMonoidal

/-- **The functor from the opening to the pointed cut category**: the completion in `N`, its projections, their
completion, the orbit quotient and its projections. -/
abbrev openedOrbitCut : Opened (centralImage J') F ⥤ OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point :=
  N.toCompleted ⋙ projectionIncl (DC) ⋙ (M).toCompleted ⋙ (q) ⋙ projectionIncl (Dq)

/-- The functor from the opening to the pointed cut category is strong monoidal, with the composite comparisons. -/
@[instance_reducible]
def openedOrbitCutMonoidal : (openedOrbitCut K passageUnitary N S).Monoidal :=
  monoidalCompOf _ _ (N.monoidalToCompleted T)
    (monoidalCompOf _ _ (projectionInclMonoidal (DC))
      (monoidalCompOf _ _ ((M).monoidalToCompleted (readingCutProjectionContractive K passageUnitary N))
        (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
          S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dq)))))

section OpenedOrbitCut

attribute [local instance] openedOrbitCutMonoidal

/-- **The functor from the opening to the pointed cut category is a dagger tensor functor.** -/
theorem openedOrbitCut_daggerTensor :
    DaggerTensorFunctor (DO) (orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point) (openedOrbitCut K passageUnitary N S) := by
  let mq := completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj
    S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
  let m₆ := projectionInclMonoidal (Dq)
  let m₄ := projectionToCompletedMonoidal K passageUnitary N
  have h₆ := projectionIncl_daggerTensor (Dq)
  have h₅ := daggerTensor_comp_of (hΦ := mq) (hΨ := m₆) (orbitProjection_daggerTensor S) h₆
  have h₄' := daggerTensor_of (d₁ := DaggerKaroubi.monoidalDagger (DC)) (d₂ := S.dagger)
    (Φ := (M).toCompleted) m₄ (fun {X Y} f => by
      have e : ∀ g : ((M).toCompleted.obj X ⟶ (M).toCompleted.obj Y),
          S.dagger.adjoint g = (M).dagger.adjoint g := fun g => by rw [S.dagger_eq]
      rw [e]
      exact (CStarNorm.completedAdjoint_embed _ f).symm)
    (fun _ _ => S.dagger.adjoint_id _) (S.dagger.adjoint_id _)
  have h₄ := daggerTensor_comp_of h₄' h₅
  have h₃ := daggerTensor_comp_of (projectionIncl_daggerTensor (DC)) h₄
  exact daggerTensor_comp_of (toCompleted_daggerTensor N) h₃

end OpenedOrbitCut

/-- **The functor to the pointed cut category is a dagger tensor functor** (Lemma 17.16): it preserves
the adjoints and its comparison maps are unitary. -/
theorem paletteOrbitCut_daggerTensor :
    DaggerTensorFunctor paletteDagger (orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point) (paletteOrbitCut K passageUnitary N S) :=
  daggerTensor_comp_of (openingInclusion_daggerTensor K passageUnitary)
    (openedOrbitCut_daggerTensor K passageUnitary N S)

section Prefix

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  [MonoidalLinear ℂ Q] {dQ : MonoidalDagger Q} (Ψ : Q ⥤ P) [hΨ : Ψ.Monoidal]

end Prefix

end SymPlGH.Evaluation.Symmetric
