module

public import SymPlGH.Evaluation.Symmetric.FermionCutCorner
public import SymPlGH.Evaluation.Symmetric.HalfBraidingCentralHom

/-!
# Central arrows along the cut chain

See Lemma 17.16. The inclusion of the completed projection corner of a central summand into the trivial
corner of the completed object is central for the half-braiding of the corner and the corner half-braiding of the
completion (`summandIsometry_central`), and so is its adjoint; the corner of an arrow of central summands commuting
with the half-braidings is central for the half-braidings of the corners (`summandCorner_map_central`); an arrow of
the completed projection palette commuting with two half-braidings has image at the pointed cut category commuting
with their images (`cut_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance cutCentralCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutCentralCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutCentralCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutCentralKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutCentralKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutCentralKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutCentralKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutCentralProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

/-- The tensor product on `M` does not increase norms. -/
local instance cutCentralProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutCentralProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutCentralProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutCentralProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutCentralProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutCentralResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance cutCentralCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance cutCentralStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves
/-- The monoidal structure on `O`. -/
local instance cutCentralMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance cutCentralPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutCentralLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutCentralOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutCentralOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutCentralOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutCentralOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutCentralCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a) {s : ℂ} (hs0 : s ≠ 0)
  (hs : (s • summandComp D N ha) ≫ N.dagger.adjoint (s • summandComp D N ha) = (summandCorner D N ha).obj.p)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

local notation "I" => IdempotentCompletion.liftFunctor N.toCompleted
local notation "E" => N.completedProjectionEquivalence

include hs0 in
/-- The projection corner of an arrow from a summand to the trivial corner of a completed object, followed by the
inverse unit of the projection equivalence, through the isometry of the corner. -/
theorem summandCorner_trivial_eq (Y : N.Completed) (x : (I).obj ⟨Z, a, ha⟩ ⟶ (E).functor.obj (trivialCorner (DC) Y)) :
    (E).inverse.map x ≫ (E).unitIso.inv.app (trivialCorner (DC) Y) =
      isometryHom (DC) (P := summandCorner D N ha) (s • summandComp D N ha) (summandIsometry_p D N ha) ≫
        (ObjectProperty.homMk ((toKaroubi N.Completed).map (s⁻¹ • (x.f : N.toCompleted.obj Z ⟶ Y))) :
          trivialCorner (DC) (N.toCompleted.obj Z) ⟶ trivialCorner (DC) Y) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  have h1 : ((E).unitIso.inv.app (trivialCorner (DC) Y)).hom =
      (E).counit.app ((E).functor.obj (trivialCorner (DC) Y)) :=
    ((E).counit_app_functor (trivialCorner (DC) Y)).symm
  change ((E).inverse.map x).hom.f ≫ ((E).unitIso.inv.app (trivialCorner (DC) Y)).hom.f =
    (s • summandComp D N ha) ≫ (s⁻¹ • (x.f : N.toCompleted.obj Z ⟶ Y))
  have h2 := congrArg Karoubi.Hom.f ((E).counit.naturality x)
  rw [Karoubi.comp_f, Karoubi.comp_f] at h2
  rw [h1]
  erw [h2]
  have key : ∀ xf : N.toCompleted.obj Z ⟶ Y, (s • summandComp D N ha) ≫ (s⁻¹ • xf) = summandComp D N ha ≫ xf :=
    fun xf => by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  exact (key _).symm

variable {Z' : C} {a' : Z' ⟶ Z'} (ha' : a' ≫ a' = a') {s' : ℂ} (hs0' : s' ≠ 0)
  (hs' : (s' • summandComp D N ha') ≫ N.dagger.adjoint (s' • summandComp D N ha') = (summandCorner D N ha').obj.p)
  {b' : HalfBraiding Z'} (hbu' : ∀ U, D.adjoint (b'.β U).hom = (b'.β U).inv)
  (hac' : ∀ U, (a' ▷ U) ≫ (b'.β U).hom = (b'.β U).hom ≫ (U ◁ a'))

end SymPlGH.Evaluation.Symmetric
