module

public import SymPlGH.Evaluation.Symmetric.FermionOpened
public import SymPlGH.Evaluation.Symmetric.FermionAssembly
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided
public import SymPlGH.Core.IdempotentCompletionFunctorMonoidal

/-!
# The fermion of the structural opening at the pointed cut category

See Lemma 17.16 and Section 17. Let `Y` be an
object of the idempotent completion of the structural opening, homogeneous of the neutral grade, with a square
`Y ⊗ Y ≅ 𝟙` and self-braiding `-1` (the fermion of a structural pointed palette), and let the neutral objects of the
structural category have half-braidings in the palette with the extras that are the images of the braiding on
themselves and transparent to the central image of the even part. Then for every selected orbit of the completed
projections of the opening of the palette with the extras, the pointed cut category carries a fermion
(`CutFermion`): an object with a unitary square contracting `ε ⊗ I_f = I_f ⊗ ε`, which moves every roster cut
(`nonempty_cutFermion_of_summand`). The object `Y` is a summand `⟨X₁, p₁⟩` of a neutral object
(`exists_neutral_summand`); its image in the opening of the palette with the extras has no nonzero arrow from the
unit (`opened_pointFree`) and has agreeing unit actions (`opened_unitEnd`); the square of `Y` contracts by its
self-braiding (`squareContracts_of_braiding`) and is carried along the monoidal functor to the completed projection
palette (`squareContracts_map`); and `nonempty_cutFermion` concludes. A neutral fermion label of the structural
opening is such an object (`nonempty_cutFermion_of_neutralFermion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe w

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)
  (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]
  {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P]
  [MonoidalLinear ℂ P] (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : D.Even T ⥤ Center P) [J'.Braided]
  (τ : centralImage J' ≅ centralImage (D.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (passage : PreservesSectorPassage (K := A) (J := D.evenCenter T) (J' := J') τ)

local notation "J" => GradeProjectors.evenCenter D T
local notation "O" => Opened (centralImage (J)) F
local notation "OP" => Opened (centralImage J') F
local notation "src" => inclusion (centralImage (J)) F
local notation "srcP" => inclusion (centralImage J') F
local notation "H" => mapOpened (centralImage (J)) (centralImage J') A τ F
local notation "DK" => GradeProjectors.karoubi (GradeProjectors.opened (J) F D (GradeProjectors.evenCenter_neutral D T))

/-- The monoidal structure on `O`. -/
local instance fermionSelStrMonoidal : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionSelStrPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionSelStrLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- The braiding on `O`. -/
local instance fermionSelStrBraided : BraidedCategory (O) :=
  braidedOpenedOfNeutral (J) F T (GradeProjectors.evenCenter_neutral D T) (D.evenCenter_passage T)
/-- The monoidal structure on `Karoubi (O)`. -/
local instance fermionSelKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance fermionSelKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance fermionSelKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance fermionSelKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The braiding on `Karoubi (O)`. -/
local instance fermionSelKaroubiBraided : BraidedCategory (Karoubi (O)) := IdempotentCompletion.braided
/-- `O` is left rigid: every object has a left dual. -/
local instance fermionSelStrLeftRigid : LeftRigidCategory (O) := openedLeftRigid (J) F
/-- `Karoubi (O)` is left rigid: every object has a left dual. -/
local instance fermionSelKaroubiLeftRigid : LeftRigidCategory (Karoubi (O)) := IdempotentCompletion.leftRigid
/-- The monoidal structure on `OP`. -/
local instance fermionSelPalMonoidal : MonoidalCategory (OP) := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance fermionSelPalPreadditive : MonoidalPreadditive (OP) := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance fermionSelPalLinear : MonoidalLinear ℂ (OP) := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi (OP)`. -/
local instance fermionSelPalKaroubiMonoidal : MonoidalCategory (Karoubi (OP)) := IdempotentCompletion.monoidal
/-- `Karoubi (OP)` is a `ℂ`-linear category. -/
local instance fermionSelPalKaroubiLinear : Linear ℂ (Karoubi (OP)) := karoubiLinear ℂ

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [Tn : N.TensorContractive]

local notation "DO" => daggerMonoidalOpened Kf passageUnitary
local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N Tn
local notation "M" => completedProjectionNorm N

/-- The monoidal structure on `N.Completed`. -/
local instance fermionSelCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted Tn
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionSelCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionSelCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance fermionSelNKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance fermionSelNKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance fermionSelNKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionSelNKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance fermionSelProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- The tensor product on `M` does not increase norms. -/
local instance fermionSelProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive (DO) N
/-- The monoidal structure on `(M).Completed`. -/
local instance fermionSelProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (completedProjectionNorm_tensorContractive (DO) N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance fermionSelProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance fermionSelProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionSelResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance fermionSelCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance fermionSelOMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance fermionSelOPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance fermionSelOLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (Oq)`. -/
local instance fermionSelOKaroubiMonoidal : MonoidalCategory (Karoubi (Oq)) := IdempotentCompletion.monoidal
/-- `Karoubi (Oq)` is a `ℂ`-linear category. -/
local instance fermionSelOKaroubiLinear : Linear ℂ (Karoubi (Oq)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (Oq)` is additive in each variable. -/
local instance fermionSelOKaroubiPreadditive : MonoidalPreadditive (Karoubi (Oq)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (Oq)` is `ℂ`-linear in each variable. -/
local instance fermionSelOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (Oq)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance fermionSelCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)


end SymPlGH.CompactOpening
