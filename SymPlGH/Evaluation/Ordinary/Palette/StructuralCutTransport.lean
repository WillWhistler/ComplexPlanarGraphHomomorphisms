module

public import SymPlGH.Evaluation.Ordinary.Palette.StructuralSourceCup
public import SymPlGH.Evaluation.Ordinary.Palette.ProjectionLift
public import SymPlGH.Evaluation.Ordinary.Palette.OrbitCutCupTransport
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut
public import SymPlGH.Evaluation.Symmetric.OrbitCutShift
public import SymPlGH.Evaluation.Symmetric.GradeRangeSplit
public import SymPlGH.Literature.CompactOpeningFunctorDagger
public import SymPlGH.Literature.CompactOpeningFunctorMonoidal

/-!
# The standard cups of structural objects at the pointed cut category

Lemma 17.16 (the comparison of the second opening with the cut is a dagger tensor functor; the central functor
from the zero-grade part).

Let a palette `P` receive the structural category `C` along a dagger tensor functor `A`, let the even neutral part be
opened in both by the fibre of the symmetry inputs, with the dagger of the unitary coordinates on the structural
opening `O`, and let the comparison `H` of the openings preserve the adjoints. Then `H` is a dagger tensor functor
(`structuralMap_daggerTensor`): its comparison maps are the trivial-sector representatives of those of `A`; it
preserves the adjoints when the palette opening carries the dagger fibre of the same unitary coordinates
(`structuralMap_map_adjoint`). Followed by the completion of the palette opening, it induces a dagger tensor functor
`Ψ` on projection objects (`structuralLift`), additive and linear. The projection object of an object `V` of `C` goes
to the projections of its image by the identity corner (`structuralCorner`), a unitary, through which `Ψ` carries the
cup of the representative of a cup `ω` of `V` to the image of the cup `A ω` (`structuralLift_cup`). When the labels of
the selected orbit are the completed images of the invertible labels of `O`, `Ψ` carries these labels to the labels
of the orbit (`structuralLabel_iso`). So a cup `ω` of unitary curl identified with a read cup of the palette by a
unitary gives standard read cups at the pointed cut category (`structuralCut_cupStandard`): the standard decomposition
of its representative over the unitary labels of `O` is carried to the cut.

The opening `O` and its idempotent completion carry the instances `gradeSplitInst1`–`gradeSplitInst11`, declared after
the instances of the reading cut (`readingCut…`), which is the order of the statements at the state datum; since
`readingCutOpenedMonoidal` applies to every opening, the family declared later is the one found for `O`. So the
statements here carry the instance terms of the state datum and apply there without unfolding instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.CompactOpening.GradeProjectors SymPlGH.Evaluation.Symmetric
open SymPlGH.NeutralReconstruction SymPlGH.ComplexDagger SymPlGH.Decision.Spaces
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy) (d : MonoidalDagger C)

attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

local notation "IN" => centralImage (GradeProjectors.evenCenter G T)
local notation "O" => Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib

variable [Ssym.fib.Faithful] {m : G.Even T → ℕ} (B : ∀ X, Module.Basis (Fin (m X)) ℂ (Ssym.fib.obj X))
  (fibreAdjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y),
    physicalMapRead Ssym.fib (B Y) (B X) ((G.evenDagger T d).adjoint f) = (physicalMapRead Ssym.fib (B X) (B Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix Ssym.fib B X Y)ᴴ * tensoratorMatrix Ssym.fib B X Y = 1)
  (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.Even T)), (η Ssym.fib v : ℂ) =
    star ((B (𝟙_ (G.Even T))).equivFun (ε Ssym.fib (1 : ℂ))) ⬝ᵥ (B (𝟙_ (G.Even T))).equivFun v)
  (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

local notation "dO" => structuralOpenedDagger Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding
local notation "KP" => DaggerKaroubi (MonoidalDagger.toComplexDagger
  (structuralOpenedDagger Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding))
local notation "dP" => DaggerKaroubi.monoidalDagger
  (structuralOpenedDagger Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding)

/-- The property `projectionProperty (dO).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance structuralCutProjectionMonoidal : (projectionProperty (dO).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (dO)

/-! ## The comparison of the openings -/

variable {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {dPal : MonoidalDagger P}
  (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  {J' : G.Even T ⥤ Center P} [J'.Braided]
  (τ : centralImage J' ≅ centralImage (GradeProjectors.evenCenter G T) ⋙ A) [hτ : NatTrans.IsMonoidal τ.hom]
  [hpass : Fact (PreservesSectorPassage (K := A) (J := GradeProjectors.evenCenter G T) (J' := J') τ)]
  {dE : MonoidalDagger (G.Even T)} (Kf : DaggerFibre dE dPal (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : P), dPal.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

local notation "H" => mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib
local notation "DPo" => daggerMonoidalOpened Kf passageUnitary

/-- The comparison of the openings, with the tensor comparison of the ambient functor. -/
@[instance_reducible]
def structuralMapMonoidal : (H).Monoidal :=
  mapOpenedMonoidal A (GradeProjectors.evenCenter G T) J' Ssym.fib τ hpass.out

attribute [local instance] structuralMapMonoidal

include hτ in
/-- **The comparison of the openings is a dagger tensor functor** when it preserves the adjoints: its comparison maps
are the trivial-sector representatives of the unitary comparison maps of `A`. -/
theorem structuralMap_daggerTensor (hA : DaggerTensorFunctor d dPal A)
    (hH : ∀ {X Y : O} (f : X ⟶ Y), (H).map ((dO).adjoint f) = (DPo).adjoint ((H).map f)) :
    DaggerTensorFunctor (dO) (DPo) (H) where
  map_adjoint f := hH f
  μ_unitary X Y := by
    let x : C := X
    let y : C := Y
    change (DPo).adjoint ((inclusion (centralImage J') Ssym.fib).map (Functor.Monoidal.μIso A x y).hom) =
      (inclusion (centralImage J') Ssym.fib).map (Functor.Monoidal.μIso A x y).inv
    rw [← openingInclusion_map_adjoint Kf passageUnitary]
    exact congrArg (inclusion (centralImage J') Ssym.fib).map (hA.μ_unitary x y)
  ε_unitary := by
    change (DPo).adjoint ((inclusion (centralImage J') Ssym.fib).map (Functor.Monoidal.εIso A).hom) =
      (inclusion (centralImage J') Ssym.fib).map (Functor.Monoidal.εIso A).inv
    rw [← openingInclusion_map_adjoint Kf passageUnitary]
    exact congrArg (inclusion (centralImage J') Ssym.fib).map hA.ε_unitary

/-! ## The comparison preserves the adjoints for the dagger fibre of the unitary coordinates -/

section UnitaryCoordinates

variable (pAdj : ∀ {X Y : G.Even T} (f : X ⟶ Y), dPal.adjoint ((centralImage J').map f) =
    (centralImage J').map ((G.evenDagger T d).adjoint f))
  (pUnit : dPal.adjoint (ε (centralImage J')) = η (centralImage J'))
  (pTensor : ∀ X Y, dPal.adjoint (δ (centralImage J') X Y) = μ (centralImage J') X Y)

include hτ in
/-- **The comparison of the openings preserves the adjoints** when the palette opening carries the dagger fibre of the
same unitary coordinates Lemmas 13.33 and 17.16: both coend daggers are the conjugate-dual adjoints of the same
conjugate vectors, and the comparison commutes with them since `A` preserves the adjoints with unitary tensor
comparison and `τ` is unitary. -/
theorem structuralMap_map_adjoint (hA : DaggerTensorFunctor d dPal A)
    (hτu : ∀ X, dPal.adjoint (τ.hom.app X) = τ.inv.app X)
    (pU : ∀ (X : G.Even T) (Y : P), dPal.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
    {X Y : O} (f : X ⟶ Y) :
    (H).map ((dO).adjoint f) =
      (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates (G.evenDagger T d) dPal (centralImage J') Ssym.fib B
        fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor) pU).adjoint ((H).map f) := by
  have hμ : ∀ X Y : C, dPal.adjoint (μ A X Y) = δ A X Y := fun X Y => by
    have h := hA.μ_unitary X Y
    rwa [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at h
  exact mapHom_openedAdjoint A τ d dPal (fun g => (hA.map_adjoint g).symm) hμ hτu
    (evenDaggerFibre G T d Ssym.fib B fibreAdjoint fibreTensor fibreUnit).vectors
    (evenDaggerFibre G T d Ssym.fib B fibreAdjoint fibreTensor fibreUnit).preserves pAdj f

end UnitaryCoordinates

/-! ## The functor to the pointed cut category -/

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

local notation "DC" => CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened Kf passageUnitary) N hN

variable (hA : DaggerTensorFunctor d dPal A)
  (hH : ∀ {X Y : Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib} (f : X ⟶ Y),
    (mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib).map
        ((structuralOpenedDagger Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding).adjoint f) =
      (daggerMonoidalOpened Kf passageUnitary).adjoint
        ((mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib).map f))

set_option quotPrecheck false in
local notation "hPN" => DaggerTensorFunctor.comp (structuralMap_daggerTensor Ssym d B fibreAdjoint fibreTensor fibreUnit
  unitaryBraiding A τ Kf passageUnitary hA hH) (toCompleted_daggerTensor N)

/-! ## The completed comparison on projection objects -/

include hA hH in
/-- **The completed comparison of the openings on projection objects**: the functor induced on projection objects by
the comparison of the openings followed by the completion of the palette opening. -/
def structuralLift : KP ⥤ DaggerKaroubi (DC).toComplexDagger :=
  projectionLift (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)

set_option quotPrecheck false in
local notation "Ψs" => structuralLift Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary
  N hA hH

include hA hH in
/-- The completed comparison on projection objects is strong monoidal. -/
@[instance_reducible]
def structuralLiftMonoidal : (Ψs).Monoidal := projectionLiftMonoidal (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)

attribute [local instance] structuralLiftMonoidal

include hA hH in
/-- **The completed comparison on projection objects is a dagger tensor functor** (Lemma 17.16). -/
theorem structuralLift_daggerTensor : DaggerTensorFunctor (dP) (DaggerKaroubi.monoidalDagger (DC)) (Ψs) :=
  projectionLift_daggerTensor (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)

include hA hH in
/-- The completed comparison on projection objects is additive. -/
theorem structuralLift_additive : (Ψs).Additive := by
  have : ((H) ⋙ N.toCompleted).Additive := inferInstance
  exact projectionLift_additive (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)

include hA hH in
/-- The completed comparison on projection objects is `ℂ`-linear. -/
theorem structuralLift_linear : (Ψs).Linear ℂ := by
  have : ((H) ⋙ N.toCompleted).Linear ℂ := inferInstance
  exact projectionLift_linear (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)

include hA hH in
/-- **The structural objects keep their images**: the completed comparison of the projection object of a structural
object is the projection of its image in the completed palette opening, by the identity corner. -/
def structuralCorner (V : C) :
    (Ψs).obj (sourceObj Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V) ≅
      (projectionIncl (DC)).obj (N.toCompleted.obj ((inclusion (centralImage J') Ssym.fib).obj (A.obj V))) :=
  (projectionProperty (DC).toComplexDagger).isoMk (IdempotentCompletion.cornerIso (Iso.refl _) (by
    change N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]))

set_option quotPrecheck false in
local notation "θs" => structuralCorner Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf
  passageUnitary N hA hH

include hA hH in
/-- The identity corner is an isometry. -/
theorem structuralCorner_isometry (V : C) :
    (θs V).hom ≫ (DaggerKaroubi.monoidalDagger (DC)).adjoint (θs V).hom = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _) ≫ (DC).adjoint (N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _) =
    N.toCompleted.map ((H).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, (DC).adjoint_id,
    Category.comp_id]

include hA hH in
/-- The identity corner is a coisometry. -/
theorem structuralCorner_coisometry (V : C) :
    (DaggerKaroubi.monoidalDagger (DC)).adjoint (θs V).hom ≫ (θs V).hom = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (DC).adjoint (N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _) ≫ (N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, (DC).adjoint_id,
    Category.comp_id]

include hA hH in
/-- **The completed comparison carries the cup of a structural object to the image of its cup in the palette**:
through the identity corners, the cup of the projection object of `V` goes to the cup `A ω` read in the projections
of the completed palette opening. -/
theorem structuralLift_cup (V : C) (ω : 𝟙_ C ⟶ V ⊗ V) :
    (ε (Ψs) ≫ (Ψs).map (sourceCup Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω) ≫ δ (Ψs) _ _) ≫
        ((θs V).hom ⊗ₘ (θs V).hom) =
      ε (projectionIncl (DC)) ≫ (projectionIncl (DC)).map (ε N.toCompleted ≫
        N.toCompleted.map (ε (inclusion (centralImage J') Ssym.fib) ≫
          (inclusion (centralImage J') Ssym.fib).map (ε A ≫ A.map ω ≫ δ A V V) ≫
            δ (inclusion (centralImage J') Ssym.fib) _ _) ≫ δ N.toCompleted _ _) ≫ δ (projectionIncl (DC)) _ _ := by
  apply DaggerKaroubi.underlying_injective
  have hs : (H).map ((inclusion (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib).map ω) =
      (inclusion (centralImage J') Ssym.fib).map (A.map ω) := mapHom_source A τ ω
  have l1 : DaggerKaroubi.underlying _ ((ε (Ψs) ≫ (Ψs).map (sourceCup Ssym d B fibreAdjoint fibreTensor fibreUnit
        unitaryBraiding ω) ≫ δ (Ψs) _ _) ≫ ((θs V).hom ⊗ₘ (θs V).hom)) =
      (DaggerKaroubi.underlying _ (ε (Ψs)) ≫ DaggerKaroubi.underlying _ ((Ψs).map (sourceCup Ssym d B fibreAdjoint
        fibreTensor fibreUnit unitaryBraiding ω)) ≫ DaggerKaroubi.underlying _ (δ (Ψs) _ _)) ≫
        (DaggerKaroubi.underlying _ (θs V).hom ⊗ₘ DaggerKaroubi.underlying _ (θs V).hom) := rfl
  have l2 : DaggerKaroubi.underlying _ (ε (Ψs)) = ε ((H) ⋙ N.toCompleted) ≫ ((H) ⋙ N.toCompleted).map (𝟙 _) :=
    projectionLift_ε_f (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)
  have l3 : DaggerKaroubi.underlying _ ((Ψs).map (sourceCup Ssym d B fibreAdjoint fibreTensor fibreUnit
      unitaryBraiding ω)) = N.toCompleted.map ((inclusion (centralImage J') Ssym.fib).map (A.map ω)) := by
    rw [← hs]
    rfl
  have l4 : DaggerKaroubi.underlying _ (δ (Ψs) (sourceObj Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V)
      (sourceObj Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V)) =
      ((H) ⋙ N.toCompleted).map (𝟙 _ ⊗ₘ 𝟙 _) ≫ δ ((H) ⋙ N.toCompleted) _ _ ≫
        (((H) ⋙ N.toCompleted).map (𝟙 _) ⊗ₘ ((H) ⋙ N.toCompleted).map (𝟙 _)) :=
    projectionLift_δ_f (dO) (DC) ((H) ⋙ N.toCompleted) (hPN)
      (sourceObj Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V)
      (sourceObj Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V)
  have l5 : DaggerKaroubi.underlying _ (θs V).hom = N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _ := rfl
  have r1 : DaggerKaroubi.underlying _ (ε (projectionIncl (DC)) ≫ (projectionIncl (DC)).map (ε N.toCompleted ≫
        N.toCompleted.map (ε (inclusion (centralImage J') Ssym.fib) ≫
          (inclusion (centralImage J') Ssym.fib).map (ε A ≫ A.map ω ≫ δ A V V) ≫
            δ (inclusion (centralImage J') Ssym.fib) _ _) ≫ δ N.toCompleted _ _) ≫ δ (projectionIncl (DC)) _ _) =
      𝟙 _ ≫ (ε N.toCompleted ≫ N.toCompleted.map (ε (inclusion (centralImage J') Ssym.fib) ≫
          (inclusion (centralImage J') Ssym.fib).map (ε A ≫ A.map ω ≫ δ A V V) ≫
            δ (inclusion (centralImage J') Ssym.fib) _ _) ≫ δ N.toCompleted _ _) ≫
        (IdempotentCompletion.includeTensorIso _ _).inv.f := rfl
  have hεH : ε (H) = (inclusion (centralImage J') Ssym.fib).map (ε A) := rfl
  have hδH : ∀ X Y : Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib,
      δ (H) X Y = (inclusion (centralImage J') Ssym.fib).map (δ A (show C from X) (show C from Y)) := fun _ _ => rfl
  have hεI : ε (inclusion (centralImage J') Ssym.fib) = 𝟙 _ := rfl
  have hδI : ∀ X Y : P, δ (inclusion (centralImage J') Ssym.fib) X Y = 𝟙 _ := fun _ _ => rfl
  refine (l1.trans ?_).trans r1.symm
  refine (congrArg₂ (fun x y => x ≫ y) (congrArg₂ (fun x y => x ≫ y) l2 (congrArg₂ (fun x y => x ≫ y) l3 l4))
    (congrArg₂ (fun x y => x ⊗ₘ y) l5 l5)).trans ?_
  simp only [IdempotentCompletion.includeTensorIso_inv_f, hεI, hδI, Functor.LaxMonoidal.comp_ε,
    Functor.OplaxMonoidal.comp_δ, Functor.comp_map, hεH, hδH, CategoryTheory.Functor.map_id, Functor.comp_obj,
    id_tensorHom_id, Functor.map_comp]
  dsimp only [mapOpened, CompactOpening.inclusion]
  simp only [Category.id_comp, Category.comp_id]
  refine (comp_id_tensorHom_id _).trans ?_
  refine Eq.trans ?_ (comp_map_comp_id N.toCompleted _ _ _).symm
  exact map_comp₃_assoc N.toCompleted _ _ _ _ _

/-! ## The labels and the standard cups at the pointed cut category -/

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

section Labels

variable (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)

include hA hH sourceRows finite unit sourceBounds sq in
/-- **The completions of the labels of the structural second opening are the labels of the orbit**: when the labels
of the selected orbit are the completed images of the invertible labels of the structural second opening, the
completed comparison of the projection object of a label is isomorphic to its label of the orbit. -/
theorem structuralLabel_iso (Sx : CompletedOrbitSelection (completedProjectionNorm N)
      (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))
    (hL : ∀ x, Sx.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (H)).obj x.obj))
    (a : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))) :
    Nonempty ((completedProjectionNorm N).toCompleted.obj ((Ψs).obj (labelObj Ssym d B fibreAdjoint fibreTensor
      fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq a)) ≅ Sx.labels.obj a) := by
  rw [hL a]
  exact ⟨(completedProjectionNorm N).toCompleted.mapIso ((projectionProperty N.dagger).isoMk
    (((IdempotentCompletion.liftFunctor N.toCompleted).mapIso ((IdempotentCompletion.liftFunctor (H)).mapIso
      (labelIso Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq
        a))).symm ≪≫ (N.completedProjectionEquivalence.counitIso.app _).symm))⟩

end Labels

section Standard

variable (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)

include hA hH sourceRows finite unit sourceBounds sq in
/-- **The cups of structural objects are standard at the pointed cut category** (Lemma 17.16):
let the labels of the selected orbit be the completed images of the invertible labels of the structural second
opening, let a cup `ω` of a structural object `V` have unitary curl, and let a unitary `w` identify the cup `A ω` with
the read cup of a word of a reading of the palette whose nonzero read maps generate the unit. Then every cup of a
reading at the pointed cut category identified with the read cup at the cut by a unitary is standard in the regular
fibre over the roster. -/
theorem structuralCut_cupStandard (hS : StructuralPointedPalette Ssym)
    (Sx : CompletedOrbitSelection (completedProjectionNorm N)
      (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))
    (hL : ∀ x, Sx.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (H)).obj x.obj))
    (squares : ∀ {W X : (completedProjectionNorm N).Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    {L : Type} {F : Alphabet L} (R : GeneratedReading dPal F) (hR : R.UnitDetects) {Aw : Word L}
    (ωR : F.homSpan .empty (.tensor Aw Aw)) {V : C} (ω : 𝟙_ C ⟶ V ⊗ V)
    (hθ : mixedCurl ω (d.adjoint ω) ≫ d.adjoint (mixedCurl ω (d.adjoint ω)) = 𝟙 V)
    (w : A.obj V ⟶ R.w Aw) (hw : w ≫ dPal.adjoint w = 𝟙 _) (hw' : dPal.adjoint w ≫ w = 𝟙 _)
    (hpal : readCup R ωR = (ε A ≫ A.map ω ≫ δ A V V) ≫ (w ⊗ₘ w))
    {L₂ : Type} {F₂ : Alphabet L₂}
    (R₂ : GeneratedReading (orbitCutDagger (completedProjectionNorm N) Sx.dagger Sx.dagger_eq Sx.labels.obj
      Sx.labels.inverse Sx.labels.unitIso Sx.labels.tensorIso Sx.point) F₂) {A₂ : Word L₂}
    (ω₂ : F₂.homSpan .empty (.tensor A₂ A₂))
    (u : R₂.w A₂ ⟶ (R.comp (paletteOrbitCut Kf passageUnitary N Sx)
      (paletteOrbitCut_daggerTensor Kf passageUnitary N Sx).map_adjoint
      (paletteOrbitCut_daggerTensor Kf passageUnitary N Sx).μ_unitary
      (paletteOrbitCut_daggerTensor Kf passageUnitary N Sx).ε_unitary
      (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero Sx) f h)).w Aw)
    (hid : CupIdentified (R.comp (paletteOrbitCut Kf passageUnitary N Sx)
      (paletteOrbitCut_daggerTensor Kf passageUnitary N Sx).map_adjoint
      (paletteOrbitCut_daggerTensor Kf passageUnitary N Sx).μ_unitary
      (paletteOrbitCut_daggerTensor Kf passageUnitary N Sx).ε_unitary
      (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero Sx) f h)) R₂ ωR ω₂ u u) :
    CupStandard (orbitCutRegularFibre Sx squares R₂) ω₂ := by
  let := Sx.finiteLabels
  let : Fintype (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))) :=
    Fintype.ofFinite _
  have := structuralLift_additive Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
    hA hH
  have := structuralLift_linear Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
    hA hH
  have hPre := (openingInclusion_daggerTensor Kf passageUnitary).comp
    ((toCompleted_daggerTensor N).comp (projectionIncl_daggerTensor (DC)))
  have hX : (projectionIncl (DC)).map (N.toCompleted.map ((inclusion (centralImage J') Ssym.fib).map w)) ≫
      (DaggerKaroubi.monoidalDagger (DC)).adjoint
        ((projectionIncl (DC)).map (N.toCompleted.map ((inclusion (centralImage J') Ssym.fib).map w))) = 𝟙 _ :=
    hPre.map_isometry hw
  have hX' : (DaggerKaroubi.monoidalDagger (DC)).adjoint
        ((projectionIncl (DC)).map (N.toCompleted.map ((inclusion (centralImage J') Ssym.fib).map w))) ≫
      (projectionIncl (DC)).map (N.toCompleted.map ((inclusion (centralImage J') Ssym.fib).map w)) = 𝟙 _ :=
    hPre.map_coisometry hw'
  have hθ₁ := structuralCorner_isometry Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf
    passageUnitary N hA hH V
  have hθ₂ := structuralCorner_coisometry Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf
    passageUnitary N hA hH V
  have hn := cup_nested_tensor (inclusion (centralImage J') Ssym.fib) N.toCompleted (projectionIncl (DC))
    (ε A ≫ A.map ω ≫ δ A V V) w
  have hc := structuralLift_cup Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N hA
    hH V ω
  refine cutCup_standard_of Kf passageUnitary N Sx squares (Ψs)
    (structuralLift_daggerTensor Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
      hA hH)
    (structuralUnitaryLabels Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit
      sourceBounds sq hS) id
    (fun b => structuralLabel_iso Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
      hA hH sourceRows finite unit sourceBounds sq Sx hL b)
    (sourceCup Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)
    (structural_standardDecomposition Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite
      unit sourceBounds sq hS (sourceCup Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)
      (sourceCup_curl_unitary Ssym d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω hθ))
    R hR ωR ((θs V).hom ≫ (projectionIncl (DC)).map (N.toCompleted.map ((inclusion (centralImage J') Ssym.fib).map w)))
    ?_ ?_ ?_ R₂ ω₂ u hid
  · exact isometry_comp (DaggerKaroubi.monoidalDagger (DC)).toComplexDagger hθ₁ hX
  · exact coisometry_comp (DaggerKaroubi.monoidalDagger (DC)).toComplexDagger hθ₂ hX'
  · exact ((congrArg (fun z => (ε (Ψs) ≫ (Ψs).map (sourceCup Ssym d B fibreAdjoint fibreTensor fibreUnit
        unitaryBraiding ω) ≫ δ (Ψs) _ _) ≫ z) (tensorHom_comp_tensorHom _ _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans hn.symm))).trans
      (congrArg (fun z => ε (projectionIncl (DC)) ≫ (projectionIncl (DC)).map (ε N.toCompleted ≫
        N.toCompleted.map (ε (inclusion (centralImage J') Ssym.fib) ≫ (inclusion (centralImage J') Ssym.fib).map z ≫
          δ (inclusion (centralImage J') Ssym.fib) _ _) ≫ δ N.toCompleted _ _) ≫ δ (projectionIncl (DC)) _ _)
        hpal.symm)

end Standard

end SymPlGH.Evaluation.Ordinary.Palette
