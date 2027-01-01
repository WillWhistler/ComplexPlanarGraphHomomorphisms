module

public import SymPlGH.Evaluation.Symmetric.FermionSelectionCut
public import SymPlGH.Evaluation.Symmetric.FiniteResolutionMap
public import SymPlGH.Evaluation.Symmetric.Notation

/-!
# The image of a neutral sector at the pointed cut category is resolved by the unit and the fermion

Lemma 17.16. The resolution of the image of a neutral object of the
palette by copies of the unit and of the image of a neutral fermion label in the completed projection palette
(`completedImage_resolution_cut`) is carried to the pointed cut category (`cutImage_resolution_neutral`), with the
image of the label identified with the cut fermion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ} {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}
  (Ssym : SymmetryInput D T monodromy)

variable {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P]
  [MonoidalLinear ℂ P] (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : D.Even T ⥤ Center P) [J'.Braided]
  (τ : centralImage J' ≅ centralImage (D.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {dE : MonoidalDagger (D.Even T)} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

open scoped Notation.img_DKs

/-! ## The neutral frame at a neutral sector of the palette -/

variable (S : CompletedOrbitSelection (completedProjectionNorm N)
  (InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib))))

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

set_option quotPrecheck false in
local notation "OC" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "pOC" => paletteOrbitCut Kf passageUnitary N S

set_option quotPrecheck false in
local notation "Jo" => completedOrbitIdeal (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "Qf" => CategoryTheory.Quotient.functor (closedOrbitRel (Jo)) ⋙
  projectionIncl (completedOrbitMonoidalDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
    S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point)

set_option quotPrecheck false in
local notation "preA" V => (completedProjectionNorm N).toCompleted.obj ((projectionIncl
  (CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened Kf passageUnitary) N hN)).obj
    (N.toCompleted.obj ((inclusion (centralImage J') Ssym.fib).obj (A.obj V))))

/-- **The image of a neutral object at the pointed cut category is resolved by the unit and the cut fermion**
(Section 17). -/
theorem cutImage_resolution_neutral (passage : PreservesSectorPassage A (D.evenCenter T) J' τ)
    (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (V : C) (hV : ((DKs).projection 1).app ((toKaroubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)).obj
      ((inclusion (centralImage (D.evenCenter T)) Ssym.fib).obj V)) = 𝟙 _)
    (hL : ∀ x, S.labels.obj x = img x.obj)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) (hcf : cf.obj = orbitLabelCut S fl) :
    FiniteResolution (fun b : Bool => if b then cf.obj else 𝟙_ (OC)) ((pOC).obj (A.obj V)) := by
  have hq : (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).Additive := inferInstance
  have hp : (projectionIncl (completedOrbitMonoidalDagger (completedProjectionNorm N) S.dagger S.dagger_eq
    S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point)).Additive := inferInstance
  have hobj := hcf.trans ((congrArg (orbitCompletedCut S) (hL fl)).trans
    (orbitCompletedCut_eq_obj Kf passageUnitary N S _))
  exact finiteResolution_map (Qf)
    (completedImage_resolution_cut Ssym A J' τ Kf passageUnitary N passage hS fl hf V hV)
    (fun b => by
      cases b
      · exact Iso.refl _
      · exact eqToIso hobj.symm)

end SymPlGH.Evaluation.Symmetric
