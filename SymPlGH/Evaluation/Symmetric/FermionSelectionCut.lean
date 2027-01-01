module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralSectorFrame
public import SymPlGH.Evaluation.Symmetric.GradeRangeNeutralFermion
public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutReading
public import SymPlGH.Evaluation.Symmetric.Notation

/-!
# The image of the neutral fermion label at the pointed cut category of a reading

See Lemma 17.16. For a symmetry input of
the structural category, the image of a label squaring to the unit in the completed projection palette has a square
(`completedImage_square_cut`), the image of a neutral fermion label has no points (`completedImage_pointFree_cut`),
and the image of a neutral object of the structural category is resolved by copies of the unit and of the image of
a neutral fermion label (`completedImage_resolution_cut`), with the monoidal structures of the completed opening of the
symmetry input and of the completed projection palette of a reading.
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

/-- **A neutral fermion label** of the completed opening of the symmetry input: a label of the neutral grade with
square the unit and self-braiding `-1`, for the balanced structure of the monodromy. -/
def NeutralFermionLabel (fl : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib))) : Prop :=
  (GradeProjectors.toStructuralGrading (DKs)).NeutralFermion
    (openedKaroubiBalancedOfMonodromySum (D.evenCenter T) Ssym.fib T D
      (GradeProjectors.evenCenter_neutral D T) (GradeProjectors.evenCenter_neutral D T)
      (GradeProjectors.evenCenter_even D T) (D.evenCenter_passage T) monodromy)
    (openedKaroubiUnit_scalarSimple (D.evenCenter T) Ssym.fib) fl

/-- The square of a neutral fermion label is `1`. -/
theorem NeutralFermionLabel.square {fl : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib))}
    (hf : NeutralFermionLabel Ssym fl) : fl ^ 2 = 1 :=
  StructuralGrading.NeutralFermion.square hf

/-- **The image of a neutral object is resolved by copies of the unit and of the image of a neutral fermion
label** in the completed projection palette (item 6 carried by `sector_resolution`). -/
theorem completedImage_resolution_cut (passage : PreservesSectorPassage A (D.evenCenter T) J' τ)
    (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (V : C) (hV : ((DKs).projection 1).app ((toKaroubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)).obj
      ((inclusion (centralImage (D.evenCenter T)) Ssym.fib).obj V)) = 𝟙 _) :
    FiniteResolution (fun b : Bool => if b then img fl.obj else 𝟙_ (completedProjectionNorm N).Completed)
      ((completedProjectionNorm N).toCompleted.obj ((projectionIncl (CStarNorm.monoidalDaggerCompleted
        (daggerMonoidalOpened Kf passageUnitary) N hN)).obj (N.toCompleted.obj ((inclusion (centralImage J')
          Ssym.fib).obj (A.obj V))))) :=
  sector_resolution D T A J' Ssym.fib τ Kf passageUnitary N passage (neutral_resolution_fermion Ssym hS hf _ hV)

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

end SymPlGH.Evaluation.Symmetric
