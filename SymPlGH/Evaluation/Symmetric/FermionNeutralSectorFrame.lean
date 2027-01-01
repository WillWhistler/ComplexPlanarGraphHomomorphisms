module

public import SymPlGH.Evaluation.Symmetric.SelectionGradeSplit
public import SymPlGH.Evaluation.Symmetric.FermionSelectionPointFree


/-!
# The resolution of the image of a neutral sector of the palette

See Lemma 17.16. Let `V` be an object of the
structural category whose image in the completed second opening is resolved by copies of the unit and of an object `f`.
Then the image of `A V` in the completed projection palette, along the opening, the completion and its projections,
is resolved by copies of the unit and of the image of `f` (`sector_resolution`): the resolution is carried to the
completed projection palette (`completedImage_resolution`) and to the image of `A V` along the comparison of the two
routes (`evenCutComparison`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ) (T : G.toStructuralGrading.Balanced)
variable {P : Type} [Category.{0} P] [MonoidalCategory P]
  [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : G.Even T ⥤ Center P) [J'.Braided]
  (F : G.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ]

local notation "J" => GradeProjectors.evenCenter G T
local notation "IN" => centralImage (J)
local notation "IP" => centralImage J'
local notation "O" => Opened (IN) F
local notation "OP" => Opened (IP) F
local notation "K" => Karoubi O
local notation "neutral" => GradeProjectors.evenCenter_neutral G T

/-- The monoidal structure on `O`. -/
local instance secFrameOpenedTensor : MonoidalCategory O := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance secFrameOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance secFrameOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear (J) F
/-- The monoidal structure on `K`. -/
local instance secFrameCornerTensor : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance secFrameCornerLinear : Linear ℂ K := karoubiLinear ℂ
/-- The monoidal structure on `OP`. -/
local instance secFrameFullOpenedTensor : MonoidalCategory OP := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance secFrameFullOpenedPreadditive : MonoidalPreadditive OP := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance secFrameFullOpenedLinear : MonoidalLinear ℂ OP := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi OP`. -/
local instance secFrameFullCornerTensor : MonoidalCategory (Karoubi OP) := IdempotentCompletion.monoidal
/-- `Karoubi OP` is a `ℂ`-linear category. -/
local instance secFrameFullCornerLinear : Linear ℂ (Karoubi OP) := karoubiLinear ℂ

variable (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

local notation "H" => mapOpened (IN) (IP) A τ F

variable {dE : MonoidalDagger (G.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : G.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

set_option quotPrecheck false in
local notation "dP" => daggerMonoidalOpened Kf passageUnitary

/-- The monoidal structure on `N.Completed`. -/
local instance secFrameCompletedTensor : MonoidalCategory N.Completed := N.monoidalCompleted hN
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance secFrameCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance secFrameCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance secFrameCompletedKaroubiTensor : MonoidalCategory (Karoubi N.Completed) :=
  IdempotentCompletion.monoidal
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance secFrameCompletedKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance secFrameCompletedKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance secFrameCompletedKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) :=
  karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted dP N hN

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance secFrameProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- The property `projectionProperty (DC).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance secFrameDCProjectionMonoidal : (projectionProperty (DC).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "E" => N.completedProjectionEquivalence

/-- The tensor product on `M` does not increase norms. -/
local instance secFrameProjectionContractive : (M).TensorContractive :=
  completedProjectionNorm_tensorContractive dP N
/-- The monoidal structure on `(M).Completed`. -/
local instance secFrameProjectionCompleted : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted inferInstance
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance secFrameProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance secFrameProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable (S : CompletedOrbitSelection (completedProjectionNorm N)
  (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) F))))

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance secFrameResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance secFrameCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `CategoryTheory.Quotient (closedOrbitRel (Jo))`. -/
local instance secFrameQuotientMonoidal : MonoidalCategory (CategoryTheory.Quotient (closedOrbitRel (Jo))) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (Jo))` is additive in each
    variable. -/
local instance secFrameQuotientPreadditive :
    MonoidalPreadditive (CategoryTheory.Quotient (closedOrbitRel (Jo))) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (Jo))` is `ℂ`-linear in each
    variable. -/
local instance secFrameQuotientLinear : MonoidalLinear ℂ (CategoryTheory.Quotient (closedOrbitRel (Jo))) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))`. -/
local instance secFrameCutKaroubiMonoidal :
    MonoidalCategory (Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))) := IdempotentCompletion.monoidal
/-- `Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))` is a `ℂ`-linear category. -/
local instance secFrameCutKaroubiLinear :
    Linear ℂ (Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))) := karoubiLinear ℂ
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance secFrameCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)
/-- The tensor product on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))` is additive in
    each variable. -/
local instance secFrameCutKaroubiPreadditive :
    MonoidalPreadditive (Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))` is `ℂ`-linear
    in each variable. -/
local instance secFrameCutKaroubiMonoidalLinear :
    MonoidalLinear ℂ (Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))) := karoubi_monoidal_linear
/-- The tensor product on `K` is additive in each variable. -/
local instance secFrameKPreadditive : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance secFrameKMonoidalLinear : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- The braiding on `O`. -/
local instance secFrameOBraided : BraidedCategory O :=
  braidedOpenedOfNeutral (J) F T (neutral) (G.evenCenter_passage T)
/-- The braiding on `K`. -/
local instance secFrameKBraided : BraidedCategory K := IdempotentCompletion.braided
/-- `O` is left rigid: every object has a left dual. -/
local instance secFrameOLeftRigid : LeftRigidCategory O := openedLeftRigid (J) F
/-- `K` is left rigid: every object has a left dual. -/
local instance secFrameKLeftRigid : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- `q` is a monoidal functor. -/
local instance secFrameQuotientProjection : (q).Monoidal :=
  completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance secFrameCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)

local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "img" Y => (completedProjectionFunctor (dP) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y)

set_option quotPrecheck false in
local notation "pre" V => (M).toCompleted.obj ((projectionIncl (DC)).obj (N.toCompleted.obj ((inclusion (IP) F).obj
  (A.obj V))))

/-- **The image of `A V` in the completed projection palette is resolved by the unit and the image of `f`** when
the image of `V` in the completed second opening is resolved by the unit and `f`. -/
theorem sector_resolution (passage : PreservesSectorPassage A (G.evenCenter T) J' τ) {V : C} {fl : K}
    (r : FiniteResolution (fun b : Bool => if b then fl else 𝟙_ K) ((toKaroubi O).obj ((inclusion (IN) F).obj V))) :
    FiniteResolution (fun b : Bool => if b then (img fl) else 𝟙_ (M).Completed) (pre V) :=
  (completedImage_resolution G T F A J' τ passage Kf passageUnitary N r).ofRetract
    ((M).toCompleted.map (evenCutComparison G T A J' F τ (dP) N V).hom)
    ((M).toCompleted.map (evenCutComparison G T A J' F τ (dP) N V).inv)
    ((M).toCompleted.mapIso (evenCutComparison G T A J' F τ (dP) N V)).hom_inv_id

end SymPlGH.Evaluation.Symmetric
