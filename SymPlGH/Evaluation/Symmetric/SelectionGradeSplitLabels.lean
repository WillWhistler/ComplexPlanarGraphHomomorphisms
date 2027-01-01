module

public import SymPlGH.Evaluation.Symmetric.SelectionGradeSplit

/-!
# A splitting of a grade projector through a family of labels carried to the pointed cut category

See Section 17. A splitting of a grade projector
of the completed second opening through a family of labels gives a splitting of the image of the grade projector of
the structural category in the pointed cut category through the images of those labels along the labels
(`evenPaletteCut_gradeSplitL`), as for copies of one label (`evenPaletteCut_gradeSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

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

attribute [local instance] selGradeOpenedTensor
attribute [local instance] selGradeOpenedPreadditive
attribute [local instance] selGradeOpenedLinear
attribute [local instance] selGradeCornerTensor
attribute [local instance] selGradeCornerLinear
attribute [local instance] selGradeFullOpenedTensor
attribute [local instance] selGradeFullOpenedPreadditive
attribute [local instance] selGradeFullOpenedLinear
attribute [local instance] selGradeFullCornerTensor
attribute [local instance] selGradeFullCornerLinear

variable (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

local notation "H" => mapOpened (IN) (IP) A τ F

variable (dP : MonoidalDagger (Opened (centralImage J') F)) (N : CStarNorm dP.toComplexDagger)
  [hN : N.TensorContractive]

attribute [local instance] selGradeCompletedTensor
attribute [local instance] selGradeCompletedPreadditive
attribute [local instance] selGradeCompletedLinear
attribute [local instance] selGradeCompletedKaroubiTensor
attribute [local instance] selGradeCompletedKaroubiLinear
attribute [local instance] selGradeCompletedKaroubiPreadditive
attribute [local instance] selGradeCompletedKaroubiMonoidalLinear

local notation "DC" => CStarNorm.monoidalDaggerCompleted dP N hN

attribute [local instance] selGradeProjectionMonoidal
attribute [local instance] selGradeDCProjectionMonoidal

local notation "M" => completedProjectionNorm N
local notation "E" => N.completedProjectionEquivalence

attribute [local instance] selGradeProjectionContractive
attribute [local instance] selGradeProjectionCompleted
attribute [local instance] selGradeProjectionCompletedPreadditive
attribute [local instance] selGradeProjectionCompletedLinear

variable (S : CompletedOrbitSelection (completedProjectionNorm N)
  (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) F))))

attribute [local instance] selGradeResolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] selGradeCongruence
attribute [local instance] selGradeQuotientMonoidal
attribute [local instance] selGradeQuotientPreadditive
attribute [local instance] selGradeQuotientLinear
attribute [local instance] selGradeCutKaroubiMonoidal
attribute [local instance] selGradeCutKaroubiLinear
attribute [local instance] selGradeCutProjectionMonoidal

set_option quotPrecheck false in
local notation "Tail" => (M).toCompleted ⋙ (q) ⋙ projectionIncl (Dq)

set_option maxHeartbeats 500000 in
/-- **A splitting of a grade projector of the completed second opening through a family of objects gives a splitting
of the image of the grade projector of the structural category in the pointed cut category** through the images of
those labels along the labels. -/
theorem evenPaletteCut_gradeSplitL (g : Γ) (V : C) {n : ℕ} (W : Fin n → K)
    (π : ∀ i, (toKaroubi O).obj ((inclusion (IN) F).obj V) ⟶ W i)
    (ι : ∀ i, W i ⟶ (toKaroubi O).obj ((inclusion (IN) F).obj V))
    (h : ((GradeProjectors.karoubi (GradeProjectors.opened (J) F G (neutral))).projection g).app
        ((toKaroubi O).obj ((inclusion (IN) F).obj V)) = ∑ i, π i ≫ ι i) :
    ∃ (π₁ : ∀ i, (evenPaletteCut G T J' F dP N S).obj (A.obj V) ⟶ (evenLabelCut G T A J' F τ dP N S).obj (W i))
      (ι₁ : ∀ i, (evenLabelCut G T A J' F τ dP N S).obj (W i) ⟶ (evenPaletteCut G T J' F dP N S).obj (A.obj V)),
      (evenPaletteCut G T J' F dP N S).map (A.map ((G.projection g).app V)) = ∑ i, π₁ i ≫ ι₁ i :=
  have _hadd := evenLabelCut_additive G T A J' F τ dP N S
  have hk : (toKaroubi O).map ((inclusion (IN) F).map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
    (karoubiOpened_projection_toKaroubi G T F g V).symm.trans h
  ⟨fun i => (Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫
      (evenLabelCut G T A J' F τ dP N S).map (π i),
    fun i => (evenLabelCut G T A J' F τ dP N S).map (ι i) ≫
      (Tail).map (evenCutComparison G T A J' F τ dP N V).inv,
    (evenPaletteCut_map_eq G T A J' F τ dP N S ((G.projection g).app V)).trans
      ((congrArg (fun z => ((Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫ z) ≫
          (Tail).map (evenCutComparison G T A J' F τ dP N V).inv)
        ((congrArg (evenLabelCut G T A J' F τ dP N S).map hk).trans
          (((evenLabelCut G T A J' F τ dP N S).map_sum _ _).trans
            (Finset.sum_congr rfl fun _ _ => (evenLabelCut G T A J' F τ dP N S).map_comp _ _)))).trans
      ((congrArg (fun z => z ≫ (Tail).map (evenCutComparison G T A J' F τ dP N V).inv)
          (Preadditive.comp_sum _ _ _)).trans
        ((Preadditive.sum_comp _ _ _).trans
          (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).trans
            ((congrArg (fun z => (Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫ z)
              (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)))))⟩

end SymPlGH.Evaluation.Symmetric
