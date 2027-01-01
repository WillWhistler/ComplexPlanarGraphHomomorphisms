module

public import SymPlGH.Literature.CompactOpeningEvenCompletedPalette
public import SymPlGH.Evaluation.Symmetric.OrbitCutShift
public import SymPlGH.Evaluation.Symmetric.ReadingSteps
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut

/-!
# The grade projectors of the structural category split through one label at a selected orbit

See Lemma 17.16. Let a palette `P` receive a structural category `C` with grade projectors along a monoidal functor
`A`, let the even neutral part be opened in both by a fibre `F`, and let the opening of `P` be completed in a
tensor-contractive C⋆ norm, with a selected orbit `S` whose labels are the images of the invertible labels
of the completed second opening `K` of `C` (`completedProjectionFunctor` after the comparison `H` of the
openings). The functor from `P` to the pointed cut category of `S` (`evenPaletteCut`) and the functor from
`K` through the labels (`evenLabelCut`) agree on the objects of `C`, up to the unit of the equivalence
between the projections of the completion and its idempotent completion (`evenCutComparison`, natural in
`C` by `evenCutComparison_natural`: the comparison of the openings carries `source f` to `source (A f)`).
The grade projector of `g` in `K` is the image of the grade projector of `C`
(`karoubiOpened_projection_toKaroubi`). Hence a splitting of the grade projectors of `K` through the
label of grade `g` gives a splitting of the image in the pointed cut category of `A (P_g)` through the
image of that label (`evenPaletteCut_gradeSplit`).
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

/-- The monoidal structure on `O`. -/
local instance selGradeOpenedTensor : MonoidalCategory O := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance selGradeOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance selGradeOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear (J) F
/-- The monoidal structure on `K`. -/
local instance selGradeCornerTensor : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance selGradeCornerLinear : Linear ℂ K := karoubiLinear ℂ
/-- The monoidal structure on `OP`. -/
local instance selGradeFullOpenedTensor : MonoidalCategory OP := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance selGradeFullOpenedPreadditive : MonoidalPreadditive OP := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance selGradeFullOpenedLinear : MonoidalLinear ℂ OP := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi OP`. -/
local instance selGradeFullCornerTensor : MonoidalCategory (Karoubi OP) := IdempotentCompletion.monoidal
/-- `Karoubi OP` is a `ℂ`-linear category. -/
local instance selGradeFullCornerLinear : Linear ℂ (Karoubi OP) := karoubiLinear ℂ

variable (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

local notation "H" => mapOpened (IN) (IP) A τ F

variable (dP : MonoidalDagger (Opened (centralImage J') F)) (N : CStarNorm dP.toComplexDagger)
  [hN : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance selGradeCompletedTensor : MonoidalCategory N.Completed := N.monoidalCompleted hN
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance selGradeCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance selGradeCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance selGradeCompletedKaroubiTensor : MonoidalCategory (Karoubi N.Completed) :=
  IdempotentCompletion.monoidal
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance selGradeCompletedKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance selGradeCompletedKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance selGradeCompletedKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) :=
  karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted dP N hN

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance selGradeProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- The property `projectionProperty (DC).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance selGradeDCProjectionMonoidal : (projectionProperty (DC).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "E" => N.completedProjectionEquivalence

/-- The tensor product on `M` does not increase norms. -/
local instance selGradeProjectionContractive : (M).TensorContractive :=
  completedProjectionNorm_tensorContractive dP N
/-- The monoidal structure on `(M).Completed`. -/
local instance selGradeProjectionCompleted : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted inferInstance
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance selGradeProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance selGradeProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable (S : CompletedOrbitSelection (completedProjectionNorm N)
  (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) F))))

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance selGradeResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance selGradeCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `CategoryTheory.Quotient (closedOrbitRel (Jo))`. -/
local instance selGradeQuotientMonoidal : MonoidalCategory (CategoryTheory.Quotient (closedOrbitRel (Jo))) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (Jo))` is additive in each
    variable. -/
local instance selGradeQuotientPreadditive :
    MonoidalPreadditive (CategoryTheory.Quotient (closedOrbitRel (Jo))) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `CategoryTheory.Quotient (closedOrbitRel (Jo))` is `ℂ`-linear in each
    variable. -/
local instance selGradeQuotientLinear : MonoidalLinear ℂ (CategoryTheory.Quotient (closedOrbitRel (Jo))) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))`. -/
local instance selGradeCutKaroubiMonoidal :
    MonoidalCategory (Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))) := IdempotentCompletion.monoidal
/-- `Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))` is a `ℂ`-linear category. -/
local instance selGradeCutKaroubiLinear :
    Linear ℂ (Karoubi (CategoryTheory.Quotient (closedOrbitRel (Jo)))) := karoubiLinear ℂ
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance selGradeCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- The unit of an equivalence followed by the inverse of a corner isomorphism is natural for every arrow
whose image is intertwined by the corner isomorphisms. -/
theorem equivalence_unit_corner_natural {Q₁ Q₂ : Type*} [Category Q₁] [Category Q₂] (Eq : Q₁ ≌ Q₂) {Z Z' : Q₁}
    {X X' : Q₂} (g : Z ⟶ Z') (κ : Eq.functor.obj Z ≅ X) (κ' : Eq.functor.obj Z' ≅ X') (x : X ⟶ X')
    (h : Eq.functor.map g ≫ κ'.hom = κ.hom ≫ x) :
    g ≫ (Eq.unitIso.app Z' ≪≫ Eq.inverse.mapIso κ').hom =
      (Eq.unitIso.app Z ≪≫ Eq.inverse.mapIso κ).hom ≫ Eq.inverse.map x := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, show g ≫ Eq.unitIso.hom.app Z' = Eq.unitIso.hom.app Z ≫ Eq.inverse.map (Eq.functor.map g)
    from Eq.unitIso.hom.naturality g, Category.assoc, ← Eq.inverse.map_comp, h, Eq.inverse.map_comp]

/-- **The functor from the palette to the pointed cut category of the selected orbit**: the opening, the
completion, its projections, their completion, the orbit quotient and its projections. -/
abbrev evenPaletteCut : P ⥤ OC :=
  inclusion (IP) F ⋙ N.toCompleted ⋙ projectionIncl (DC) ⋙ (M).toCompleted ⋙ (q) ⋙ projectionIncl (Dq)

/-- **The functor from the completed second opening to the pointed cut category, through the labels**:
the comparison of the openings, the projection corners of the completion, the orbit quotient and its
projections. -/
abbrev evenLabelCut : K ⥤ OC :=
  IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor dP N ⋙ (q) ⋙ projectionIncl (Dq)

/-- The cut of the identity of an object of the structural category, along the comparison of the
openings, is the identity corner. -/
def evenCornerIso (V : C) :
    (projectionProperty N.dagger).ι.obj ((projectionIncl (DC)).obj
        (N.toCompleted.obj ((inclusion (IP) F).obj (A.obj V)))) ≅
      (IdempotentCompletion.liftFunctor N.toCompleted).obj
        ((IdempotentCompletion.liftFunctor (H)).obj ((toKaroubi O).obj ((inclusion (IN) F).obj V))) :=
  IdempotentCompletion.cornerIso (Iso.refl _) (by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ N.toCompleted.map ((H).map (𝟙 _))
    erw [(H).map_id, N.toCompleted.map_id])

/-- **The comparison of the two routes on the projections of the completion**: the unit of the
equivalence between the projections and the idempotent completion, followed by the identity corner. -/
def evenCutComparison (V : C) :
    (projectionIncl (DC)).obj (N.toCompleted.obj ((inclusion (IP) F).obj (A.obj V))) ≅
      (E).inverse.obj ((IdempotentCompletion.liftFunctor N.toCompleted).obj
        ((IdempotentCompletion.liftFunctor (H)).obj ((toKaroubi O).obj ((inclusion (IN) F).obj V)))) :=
  (E).unitIso.app _ ≪≫ (E).inverse.mapIso (evenCornerIso G T A J' F τ dP N V)

/-- **The comparison is natural in the structural category**: the comparison of the openings carries the
source of `f` to the source of `A f`. -/
theorem evenCutComparison_natural {V V' : C} (f : V ⟶ V') :
    (projectionIncl (DC)).map (N.toCompleted.map ((inclusion (IP) F).map (A.map f))) ≫
        (evenCutComparison G T A J' F τ dP N V').hom =
      (evenCutComparison G T A J' F τ dP N V).hom ≫ (E).inverse.map
        ((IdempotentCompletion.liftFunctor N.toCompleted).map ((IdempotentCompletion.liftFunctor (H)).map
          ((toKaroubi O).map ((inclusion (IN) F).map f)))) := by
  have key : (E).functor.map ((projectionIncl (DC)).map (N.toCompleted.map ((inclusion (IP) F).map (A.map f)))) ≫
      (evenCornerIso G T A J' F τ dP N V').hom =
      (evenCornerIso G T A J' F τ dP N V).hom ≫ (IdempotentCompletion.liftFunctor N.toCompleted).map
        ((IdempotentCompletion.liftFunctor (H)).map ((toKaroubi O).map ((inclusion (IN) F).map f))) := by
    apply Karoubi.hom_ext
    change N.toCompleted.map ((inclusion (IP) F).map (A.map f)) ≫ (𝟙 _ ≫ 𝟙 _) =
      (𝟙 _ ≫ 𝟙 _) ≫ N.toCompleted.map ((H).map ((inclusion (IN) F).map f))
    have hs : (H).map ((inclusion (IN) F).map f) = (inclusion (IP) F).map (A.map f) :=
      mapHom_source A τ f
    rw [hs]
    simp only [Category.id_comp, Category.comp_id]
    rfl
  exact equivalence_unit_corner_natural (E) _ _ _ _ key

set_option quotPrecheck false in
local notation "Tail" => (M).toCompleted ⋙ (q) ⋙ projectionIncl (Dq)

/-- **The two routes agree on the arrows of the structural category**: through the comparisons, the image
of `A f` in the pointed cut category is the image of the source of `f` through the labels. -/
theorem evenPaletteCut_map_comparison {V V' : C} (f : V ⟶ V') :
    (evenPaletteCut G T J' F dP N S).map (A.map f) ≫ (Tail).map (evenCutComparison G T A J' F τ dP N V').hom =
      (Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫
        (evenLabelCut G T A J' F τ dP N S).map ((toKaroubi O).map ((inclusion (IN) F).map f)) := by
  change (Tail).map ((projectionIncl (DC)).map (N.toCompleted.map ((inclusion (IP) F).map (A.map f)))) ≫
      (Tail).map (evenCutComparison G T A J' F τ dP N V').hom =
    (Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫
      (Tail).map ((E).inverse.map ((IdempotentCompletion.liftFunctor N.toCompleted).map
        ((IdempotentCompletion.liftFunctor (H)).map ((toKaroubi O).map ((inclusion (IN) F).map f)))))
  exact ((Tail).map_comp _ _).symm.trans
    ((congrArg (Tail).map (evenCutComparison_natural G T A J' F τ dP N f)).trans ((Tail).map_comp _ _))

/-- **The grade projector of the completed second opening on the image of an object of the structural
category is the image of its grade projector.** -/
theorem karoubiOpened_projection_toKaroubi (g : Γ) (V : C) :
    ((GradeProjectors.karoubi (GradeProjectors.opened (J) F G (neutral))).projection g).app
        ((toKaroubi O).obj ((inclusion (IN) F).obj V)) =
      (toKaroubi O).map ((inclusion (IN) F).map ((G.projection g).app V)) := by
  apply Karoubi.hom_ext
  exact Category.id_comp _

/-- Additive functors compose, with every instance found by unification. -/
alias selAdditive_comp := SymPlGH.Evaluation.Ordinary.Palette.additive_comp_of

/-- The functor through the labels is additive. -/
theorem evenLabelCut_additive : (evenLabelCut G T A J' F τ dP N S).Additive := by
  have h₁ : (IdempotentCompletion.liftFunctor (H)).Additive := karoubi_lift_additive (H)
  have h₂ : (IdempotentCompletion.liftFunctor N.toCompleted).Additive := karoubi_lift_additive N.toCompleted
  have h₃ : (E).inverse.Additive := CStarNorm.completedProjectionEquivalence_inverseAdditive N
  have h₄ : (M).toCompleted.Additive := inferInstance
  have h₅ : (q).Additive := inferInstance
  have h₆ : (projectionIncl (Dq)).Additive := inferInstance
  have hP : (completedProjectionFunctor dP N).Additive := by
    change ((IdempotentCompletion.liftFunctor N.toCompleted) ⋙ (E).inverse ⋙ (M).toCompleted).Additive
    exact selAdditive_comp _ _ h₂ (selAdditive_comp _ _ h₃ h₄)
  exact selAdditive_comp _ _ h₁ (selAdditive_comp _ _ hP (selAdditive_comp _ _ h₅ h₆))

/-- **The image of an arrow of the structural category in the pointed cut category is its image through the
labels**, conjugated by the comparison. -/
theorem evenPaletteCut_map_eq {V V' : C} (f : V ⟶ V') :
    (evenPaletteCut G T J' F dP N S).map (A.map f) =
      ((Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫
        (evenLabelCut G T A J' F τ dP N S).map ((toKaroubi O).map ((inclusion (IN) F).map f))) ≫
        (Tail).map (evenCutComparison G T A J' F τ dP N V').inv :=
  (Iso.eq_comp_inv ((Tail).mapIso (evenCutComparison G T A J' F τ dP N V'))).mpr
    (evenPaletteCut_map_comparison G T A J' F τ dP N S f)

set_option maxHeartbeats 500000 in
/-- **A splitting of a grade projector of the completed second opening through one label gives a splitting
of the image of the grade projector of the structural category in the pointed cut category**, through the
image of that label along the labels. -/
theorem evenPaletteCut_gradeSplit (good : InvertibleLabel K → Prop) (g : Γ) (V : C)
    (hsplit : ∃ x : InvertibleLabel K, good x ∧ ∃ (n : ℕ)
      (π : Fin n → ((toKaroubi O).obj ((inclusion (IN) F).obj V) ⟶
        (IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj))
      (ι : Fin n → ((IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj ⟶
        (toKaroubi O).obj ((inclusion (IN) F).obj V))),
      ((GradeProjectors.karoubi (GradeProjectors.opened (J) F G (neutral))).projection g).app
        ((toKaroubi O).obj ((inclusion (IN) F).obj V)) = ∑ i, π i ≫ ι i) :
    ∃ x : InvertibleLabel K, good x ∧ ∃ (n : ℕ)
      (π : Fin n → ((evenPaletteCut G T J' F dP N S).obj (A.obj V) ⟶
        (evenLabelCut G T A J' F τ dP N S).obj ((IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj)))
      (ι : Fin n → ((evenLabelCut G T A J' F τ dP N S).obj ((IdempotentCompletion.liftFunctor (𝟭 O)).obj x.obj) ⟶
        (evenPaletteCut G T J' F dP N S).obj (A.obj V))),
      (evenPaletteCut G T J' F dP N S).map (A.map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
  Exists.elim hsplit fun x ⟨hx, n, π, ι, h⟩ =>
    have _hadd := evenLabelCut_additive G T A J' F τ dP N S
    have hk : (toKaroubi O).map ((inclusion (IN) F).map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
      (karoubiOpened_projection_toKaroubi G T F g V).symm.trans h
    ⟨x, hx, n, fun i => (Tail).map (evenCutComparison G T A J' F τ dP N V).hom ≫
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
