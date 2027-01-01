module

public import SymPlGH.Literature.CompactOpeningEvenCompletedPalette
public import SymPlGH.Literature.CompactOpeningUnitaryFibreCompletion
public import SymPlGH.Literature.CompactOpeningEvenUnitaryRows
public import SymPlGH.Literature.CompactOpeningEvenPointedCanonicalCurl
public import SymPlGH.Literature.CompactOpeningCompletedProjectionPositive

/-!
# The selected orbit of the positive even opening

The chosen unitary fibre gives the dagger and maximal norm of the
actual full-palette opening. Its completed projections carry the
structural labels, and their finite resolutions select the orbit
with the original scalar read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ComplexDagger Matrix
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open NeutralReconstruction

universe u v w uP vP uL

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ) (T : G.toStructuralGrading.Balanced)

variable {P : Type uP} [Category.{vP} P] [MonoidalCategory P]
  [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  (J' : G.Even T ⥤ Center P) [J'.Braided] [(centralImage J').Additive] [(centralImage J').Linear ℂ]
  (F : G.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Faithful]

variable (structuralDagger : MonoidalDagger C) (paletteDagger : MonoidalDagger P)
variable {m : G.Even T → ℕ} (B : ∀ X, Module.Basis (Fin (m X)) ℂ (F.obj X))
variable (fibreAdjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y),
    physicalMapRead F (B Y) (B X) ((structuralDagger.fullSubcategory (G.evenProperty T)).adjoint f) =
      (physicalMapRead F (B X) (B Y) f)ᴴ)
variable (fibreTensor : ∀ X Y, (tensoratorMatrix F B X Y)ᴴ * tensoratorMatrix F B X Y = 1)
variable (fibreUnit : ∀ v : F.obj (𝟙_ (G.Even T)), (η F v : ℂ) =
    star ((B (𝟙_ (G.Even T))).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ (G.Even T))).equivFun v)

variable (paletteAdjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y), paletteDagger.adjoint ((centralImage J').map f) =
    (centralImage J').map ((structuralDagger.fullSubcategory (G.evenProperty T)).adjoint f))
variable (paletteUnit : paletteDagger.adjoint (ε (centralImage J')) = η (centralImage J'))
variable (paletteTensor : ∀ X Y, paletteDagger.adjoint (δ (centralImage J') X Y) = μ (centralImage J') X Y)
variable (palettePassage : ∀ (X : G.Even T) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

local notation "DE" => structuralDagger.fullSubcategory (G.evenProperty T)
local notation "K" => daggerFibreOfUnitaryCoordinates (DE) paletteDagger (centralImage J') F B fibreAdjoint fibreTensor
  fibreUnit paletteAdjoint paletteUnit paletteTensor

/-- The monoidal structure on `Opened (centralImage J') F`. -/
local instance fullOpeningTensor : MonoidalCategory (Opened (centralImage J') F) := monoidalOpened J' F
/-- The tensor product on `Opened (centralImage J') F` is additive in each variable. -/
local instance fullOpeningPreadditive : MonoidalPreadditive (Opened (centralImage J') F) :=
    monoidal_opened_preadditive J' F
/-- The tensor product on `Opened (centralImage J') F` is `ℂ`-linear in each variable. -/
local instance fullOpeningLinear : MonoidalLinear ℂ (Opened (centralImage J') F) := monoidal_opened_linear J' F

/-- The monoidal dagger of the full opening of the actual unitary fibre. -/
def fullEvenPaletteOpenedDagger : MonoidalDagger (Opened (centralImage J') F) :=
  daggerMonoidalOpened (K) palettePassage

local notation "DO" => fullEvenPaletteOpenedDagger G T J' F structuralDagger paletteDagger
  B fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage

variable (sourceBounds : ∀ {X Y : P} (f : X ⟶ Y), ∃ r : ℝ, paletteDagger.toComplexDagger.SquareBound f r)
variable (sourceRows : ∀ X : P, paletteDagger.toComplexDagger.RowState X)
variable {L : Type uL} {γ : L → G.Even T} (sectors : SectorDecomposition γ) {j : L}
  (unitSector : γ j ≅ 𝟙_ (G.Even T)) (sectorLive : ∀ k, 𝟙 (γ k) ≠ 0)

/-- The full palette uses the actual maximal C⋆ norm of its positive
unitary-fibre coend. -/
def fullEvenPaletteOpeningNorm : CStarNorm (DO).toComplexDagger :=
  maximalOpeningNormOfUnitaryCoordinates (DE) paletteDagger J' F B fibreAdjoint fibreTensor fibreUnit
    paletteAdjoint paletteUnit paletteTensor palettePassage sourceBounds sourceRows sectors unitSector sectorLive

local notation "N" => fullEvenPaletteOpeningNorm G T J' F structuralDagger paletteDagger
  B fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage
  sourceBounds sourceRows sectors unitSector sectorLive

/-- The full even palette opening norm is tensor contractive. -/
theorem fullEvenPaletteOpeningNorm_tensorContractive : (N).TensorContractive :=
  maximalOpeningNormOfUnitaryCoordinates_tensorContractive (DE) paletteDagger J' F B
    fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage
    sourceBounds sourceRows sectors unitSector sectorLive

/-- The tensor product on `N` does not increase norms. -/
local instance paletteContractive : (N).TensorContractive :=
  fullEvenPaletteOpeningNorm_tensorContractive G T J' F structuralDagger paletteDagger
    B fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage
    sourceBounds sourceRows sectors unitSector sectorLive

/-- The monoidal structure on `(N).Completed`. -/
local instance paletteCompletedTensor : MonoidalCategory (N).Completed :=
  (N).monoidalCompleted (paletteContractive G T J' F structuralDagger paletteDagger
    B fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage
    sourceBounds sourceRows sectors unitSector sectorLive)
/-- The tensor product on `(N).Completed` is additive in each variable. -/
local instance paletteCompletedPreadditive : MonoidalPreadditive (N).Completed :=
  (N).monoidal_completed_preadditive
/-- The tensor product on `(N).Completed` is `ℂ`-linear in each variable. -/
local instance paletteCompletedLinear : MonoidalLinear ℂ (N).Completed :=
  (N).monoidal_completed_linear
/-- The monoidal structure on `Karoubi (N).Completed`. -/
local instance paletteKaroubiTensor : MonoidalCategory (Karoubi (N).Completed) :=
  IdempotentCompletion.monoidal
/-- `Karoubi (N).Completed` is a `ℂ`-linear category. -/
local instance paletteKaroubiLinear : Linear ℂ (Karoubi (N).Completed) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (N).Completed` is additive in each variable. -/
local instance paletteKaroubiPreadditive : MonoidalPreadditive (Karoubi (N).Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (N).Completed` is `ℂ`-linear in each variable. -/
local instance paletteKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (N).Completed) :=
  karoubi_monoidal_linear
/-- The property `projectionProperty (N).dagger` contains the unit and is closed under the tensor
    product. -/
local instance paletteProjectionMonoidal : (projectionProperty (N).dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (CStarNorm.monoidalDaggerCompleted (DO) (N) inferInstance)

local notation "M" => completedProjectionNorm (N)

/-- The tensor product on `M` does not increase norms. -/
local instance paletteProjectionContractive : (M).TensorContractive :=
  completedProjectionNorm_tensorContractive (DO) (N)

local notation "J" => GradeProjectors.evenCenter G T
local notation "O" => Opened (centralImage (J)) F
local notation "OP" => Opened (centralImage J') F
local notation "KO" => Karoubi (O)
local notation "neutral" => GradeProjectors.evenCenter_neutral G T
local notation "even" => GradeProjectors.evenCenter_even G T
local notation "pass" => GradeProjectors.evenCenter_passage G T

/-- The monoidal structure on `O`. -/
local instance structuralOpenedTensor : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance structuralOpenedPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance structuralOpenedLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- `O` is left rigid: every object has a left dual. -/
local instance structuralOpenedRigid : LeftRigidCategory (O) := openedLeftRigid (J) F
/-- The braiding on `O`. -/
local instance structuralOpenedBraided : BraidedCategory (O) := braidedOpenedOfNeutral (J) F T (neutral) (pass)
/-- The monoidal structure on `KO`. -/
local instance structuralKaroubiTensor : MonoidalCategory (KO) := IdempotentCompletion.monoidal
/-- `KO` is a `ℂ`-linear category. -/
local instance structuralKaroubiLinear : Linear ℂ (KO) := karoubiLinear ℂ
/-- The tensor product on `KO` is additive in each variable. -/
local instance structuralKaroubiPreadditive : MonoidalPreadditive (KO) := karoubi_monoidal_preadditive
/-- The tensor product on `KO` is `ℂ`-linear in each variable. -/
local instance structuralKaroubiMonoidalLinear : MonoidalLinear ℂ (KO) := karoubi_monoidal_linear
/-- `KO` is left rigid: every object has a left dual. -/
local instance structuralKaroubiRigid : LeftRigidCategory (KO) := IdempotentCompletion.leftRigid
/-- The braiding on `KO`. -/
local instance structuralKaroubiBraided : BraidedCategory (KO) := IdempotentCompletion.braided

variable (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
variable (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (passage : PreservesSectorPassage A (G.evenCenter T) J' τ)
variable (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y))

local notation "H" => mapOpened (centralImage (J)) (centralImage J') A τ F
local notation "grades" => GradeProjectors.toStructuralGrading
  (GradeProjectors.karoubi (GradeProjectors.opened (J) F G (neutral)))
local notation "balanced" => openedKaroubiBalancedOfMonodromySum (J) F T G (neutral) (neutral) (even) (pass) monodromy

/-- The orbit selected from the actual maximal opening norm. The
selected groupoid uses the structural invertible labels and its
unit read preserves the original scalar. -/
def selectEvenCompletedPaletteOfUnitaryCoordinates
    (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X, G.Homogeneous X g ∧ 𝟙 X ≠ 0)
    (openedStructuralDagger : ComplexDagger (O)) (openedStructuralRows : ∀ X, openedStructuralDagger.RowState X)
    (cover : ∀ W : (OP), ∃ (X : (O)) (i : W ⟶ (H).obj X) (p : (H).obj X ⟶ W), i ≫ p = 𝟙 W)
    (curl : ∀ X, ScalarSimple X → (grades).homogeneous X 1 → (balanced).twist.app X = -𝟙 X →
      ∃ (Y : (KO)) (cup : 𝟙_ (KO) ⟶ Y ⊗ X) (cap : Y ⊗ X ⟶ 𝟙_ (KO)),
        cup ≫ cap = 𝟙 (𝟙_ (KO)) ∧ (balanced).twist.app X = selfExchangeCurl cup cap)
    (unitLive : 𝟙 (𝟙_ P) ≠ 0) :
    CompletedOrbitSelection (M) (InvertibleLabel (KO)) := by
  letI : (inclusion (centralImage (J)) F).Faithful := inclusion_faithful sectors unitSector
  letI : (inclusion (centralImage J') F).Faithful := inclusion_faithful sectors unitSector
  have live : 𝟙 (𝟙_ (OP)) ≠ 0 := by
    intro zero
    apply unitLive
    apply (inclusion (centralImage J') F).map_injective
    rw [(inclusion (centralImage J') F).map_id, (inclusion (centralImage J') F).map_zero]
    exact zero
  have pointed := evenCompletedPalette_pointed G T A J' F τ passage (DO) (N) monodromy sq support B
    openedStructuralDagger openedStructuralRows cover curl
  exact selectEvenCompletedPalette G T A J' F τ passage (DO) (N) pointed live

/-- Apply the full compact opening to the ordinary physical curl in the structural category.
The normalized odd curl and positive structural rows are constructed from the same chosen fibre. -/
def selectEvenCompletedPaletteOfSourceCurl
    (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X, G.Homogeneous X g ∧ 𝟙 X ≠ 0)
    (structuralUnit : ScalarSimple (𝟙_ C))
    (finite : SymPlGH.HasFinDimHom (G.Even T))
    (structuralRows : ∀ X : C, structuralDagger.toComplexDagger.RowState X)
    (structuralBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, structuralDagger.toComplexDagger.SquareBound f r)
    (unitaryBraid : ∀ X Y : C, structuralDagger.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (cover : ∀ W : P, ∃ (X : C) (i : W ⟶ A.obj X) (p : A.obj X ⟶ W), i ≫ p = 𝟙 W)
    (canonical : ∀ X, G.Homogeneous X 1 →
      T.twist.app X = rightTensorCurl (η_ X (Xᘁ)) (structuralDagger.adjoint (η_ X (Xᘁ))) (β_ X X).hom)
    (unitLive : 𝟙 (𝟙_ P) ≠ 0) :
    CompletedOrbitSelection (M) (InvertibleLabel (KO)) := by
  let structuralFibre := G.evenDaggerFibre T structuralDagger F B fibreAdjoint fibreTensor fibreUnit
  let openedDagger := daggerMonoidalOpened structuralFibre
    (fullSubcategoryCenter_passageUnitary (G.evenProperty T) structuralDagger (fun X Y => unitaryBraid X.obj Y))
  let rows := G.evenOpenedRowStateOfUnitaryCoordinates T structuralDagger F B fibreAdjoint fibreTensor fibreUnit
    structuralRows finite structuralUnit
  let projections := G.evenOpenedKaroubi_exists_sameProjection T structuralDagger F B fibreAdjoint fibreTensor fibreUnit
    structuralRows finite structuralUnit unitaryBraid structuralBounds sq
  letI : (inclusion (centralImage (J)) F).Faithful := inclusion_faithful sectors unitSector
  have fibreFinite (X : G.Even T) : FiniteDimensional ℂ (F.obj X : Type) := Module.Finite.of_basis (B X)
  have semisimple := G.evenOpenedKaroubi_semisimple T F sq fibreFinite openedDagger.toComplexDagger rows
  have normalized := evenFibre_normalizedOddCurl_of_canonical G T F openedDagger (rows _)
    projections (fun X grade => opened_rightCurl_eq_of_source G T F structuralDagger.toComplexDagger openedDagger
      (fun f => structuralFibre.daggerOpened_source f) (canonical X grade)) sq monodromy B semisimple
  have coverOpened (W : (OP)) : ∃ (X : (O)) (i : W ⟶ (H).obj X) (p : (H).obj X ⟶ W), i ≫ p = 𝟙 W := by
    let W₀ : P := W
    obtain ⟨X, i, p, split⟩ := cover W₀
    let inc := inclusion (centralImage J') F
    have eq : inc.map i ≫ inc.map p = 𝟙 (inc.obj W₀) :=
      (inc.map_comp i p).symm.trans
        ((congrArg (fun f : W₀ ⟶ W₀ => inc.map f) split).trans (inc.map_id W₀))
    exact ⟨(show (O) from X), inc.map i, inc.map p, eq⟩
  exact selectEvenCompletedPaletteOfUnitaryCoordinates G T J' F structuralDagger paletteDagger
    B fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage
    sourceBounds sourceRows sectors unitSector sectorLive A τ passage monodromy sq support
    openedDagger.toComplexDagger rows coverOpened normalized unitLive
end SymPlGH.CompactOpening.GradeProjectors
