module

public import SymPlGH.Literature.CompactOpeningUnitaryPaletteSelection

/-!
# The labels of the selected orbit of the positive even opening

The orbit selected from the ordinary physical curl
(`selectEvenCompletedPaletteOfSourceCurl`) carries the labels of the completed even palette: the images of
the invertible labels of the structural opening through the comparison of the openings and the projection corners
(`selectEvenCompletedPaletteOfSourceCurl_labels`). At each invertible label this is the value of the completed
projection functor at the image of the label (`selectEvenCompletedPaletteOfSourceCurl_labels_obj`), written with
the values of functors as a definition (`functorValue`), so that the identity is compared with other forms of the
same instances through the functors and the objects.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ComplexDagger Matrix
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open NeutralReconstruction

universe u v w uP vP uL u₁ v₁ u₂ v₂

/-- The value of a functor at an object, as a definition: two such values are compared through their functors and
their objects. -/
def functorValue {A₀ : Type u₁} [Category.{v₁} A₀] {B₀ : Type u₂} [Category.{v₂} B₀] (Φ : A₀ ⥤ B₀) (a : A₀) : B₀ :=
  Φ.obj a

/-- Equal functors at equal objects have equal values. -/
theorem functorValue_congr {A₀ : Type u₁} [Category.{v₁} A₀] {B₀ : Type u₂} [Category.{v₂} B₀] {Φ Φ' : A₀ ⥤ B₀}
    {a a' : A₀} (hΦ : Φ = Φ') (ha : a = a') : functorValue Φ a = Φ'.obj a' := by
  subst hΦ
  subst ha
  rfl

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
variable (sourceBounds : ∀ {X Y : P} (f : X ⟶ Y), ∃ r : ℝ, paletteDagger.toComplexDagger.SquareBound f r)
variable (sourceRows : ∀ X : P, paletteDagger.toComplexDagger.RowState X)
variable {L : Type uL} {γ : L → G.Even T} (sectors : SectorDecomposition γ) {j : L}
  (unitSector : γ j ≅ 𝟙_ (G.Even T)) (sectorLive : ∀ k, 𝟙 (γ k) ≠ 0)

attribute [local instance] fullOpeningTensor fullOpeningPreadditive fullOpeningLinear paletteContractive
  paletteCompletedTensor paletteCompletedPreadditive paletteCompletedLinear paletteKaroubiTensor
  paletteKaroubiLinear paletteKaroubiPreadditive paletteKaroubiMonoidalLinear paletteProjectionMonoidal
  paletteProjectionContractive structuralOpenedTensor structuralOpenedPreadditive structuralOpenedLinear
  structuralOpenedRigid structuralOpenedBraided structuralKaroubiTensor structuralKaroubiLinear
  structuralKaroubiPreadditive structuralKaroubiMonoidalLinear structuralKaroubiRigid structuralKaroubiBraided

/-- The tensor product of the completion of the projections of the full palette opening. -/
local instance labelsProjectionTensor : MonoidalCategory (completedProjectionNorm (fullEvenPaletteOpeningNorm G T J' F
    structuralDagger paletteDagger B fibreAdjoint fibreTensor fibreUnit paletteAdjoint paletteUnit paletteTensor
    palettePassage sourceBounds sourceRows sectors unitSector sectorLive)).Completed :=
  CStarNorm.monoidalCompleted _ inferInstance

variable (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
variable (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (passage : PreservesSectorPassage A (G.evenCenter T) J' τ)
variable (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y))

/-- **The label of the orbit selected from the ordinary physical curl at an invertible label** of the structural
opening is the completed projection of its image under the comparison of the openings. -/
theorem selectEvenCompletedPaletteOfSourceCurl_labels_obj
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
    (unitLive : 𝟙 (𝟙_ P) ≠ 0) (x : InvertibleLabel (Karoubi (Opened (centralImage (G.evenCenter T)) F))) :
    (selectEvenCompletedPaletteOfSourceCurl G T J' F structuralDagger paletteDagger B fibreAdjoint fibreTensor
      fibreUnit paletteAdjoint paletteUnit paletteTensor palettePassage sourceBounds sourceRows sectors unitSector
      sectorLive A τ passage monodromy sq support structuralUnit finite structuralRows structuralBounds unitaryBraid
      cover canonical unitLive).labels.obj x =
    functorValue (completedProjectionFunctor
        (fullEvenPaletteOpenedDagger G T J' F structuralDagger paletteDagger B fibreAdjoint fibreTensor fibreUnit
          paletteAdjoint paletteUnit paletteTensor palettePassage)
        (fullEvenPaletteOpeningNorm G T J' F structuralDagger paletteDagger B fibreAdjoint fibreTensor fibreUnit
          paletteAdjoint paletteUnit paletteTensor palettePassage sourceBounds sourceRows sectors unitSector
          sectorLive))
      (functorValue (IdempotentCompletion.liftFunctor
        (mapOpened (centralImage (G.evenCenter T)) (centralImage J') A τ F)) x.obj) :=
  rfl

end SymPlGH.CompactOpening.GradeProjectors
