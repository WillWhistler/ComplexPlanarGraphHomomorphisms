module

public import SymPlGH.Evaluation.Symmetric.ReadingCutHalfBraiding
public import SymPlGH.Evaluation.Symmetric.CutUnitSpanCut

/-!
# Central spanning points at the pointed cut category with the monoidal structure of the reading at the cut

See Lemma 17.16. The functor from the completed projection palette to the pointed cut category is full
(`readingCutQf_map_surjective`) and additive, carries central arrows to central arrows for the carried half-braidings
(`readingCutQf_central`) and the half-braiding of the unit to the half-braiding of the unit
(`readingCutUnit_halfBraiding`). So points of the completed image of a palette object central for the half-braiding of
the unit and the completed half-braiding, spanning its points over the endomorphisms of the unit, are carried to
points of its image at the pointed cut category central for the carried half-braiding `readingCutHB`, spanning its
points over the endomorphisms of the unit (`readingCut_unitSpan`); and arrows from an image object spanned on images
are spanned (`readingCut_fermionSpan`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v uS vS w

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

local notation "DO" => daggerMonoidalOpened K passageUnitary

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N T
local notation "M" => completedProjectionNorm N

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

attribute [local instance] readingCutHBStable

variable {Z : P} (b : HalfBraiding Z) (t : ∀ A, (centralPassage J' A Z).inv = (b.β ((centralImage J').obj A)).hom)

set_option quotPrecheck false in
local notation "Qf" => (CategoryTheory.Quotient.functor (closedOrbitRel (J))) ⋙ projectionIncl (Dq)

/-- **The functor from the completed projection palette to the pointed cut category is full.** -/
theorem readingCutQf_map_surjective {X Y : (M).Completed} (x : (Qf).obj X ⟶ (Qf).obj Y) :
    ∃ g : X ⟶ Y, (Qf).map g = x := by
  have hs := (CategoryTheory.Quotient.functor (closedOrbitRel (J))).map_surjective x.hom.f
  obtain ⟨g, hg⟩ := hs
  exact ⟨g, ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hg)⟩

/-- The functor from the completed projection palette to the pointed cut category is additive. -/
theorem readingCutQf_additive : (Qf).Additive := by
  have h₁ : (CategoryTheory.Quotient.functor (closedOrbitRel (J))).Additive := inferInstance
  have h₂ : (projectionIncl (Dq)).Additive := inferInstance
  infer_instance

/-- **The carried half-braiding of the unit at the pointed cut category is the half-braiding of the unit.** -/
theorem readingCutUnit_halfBraiding (U : OC) :
    ((cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (J))
      (𝟙_ (Center (M).Completed)).2)).β U).hom = ((unitHB (Q := OC)).β U).hom :=
  (cornerHalfBraiding_congr (Dq) (fun W => quotientHalfBraiding_unit (closedOrbitRel (J)) W) U).trans
    (cornerHalfBraiding_unit (Dq) U)

/-- **The functor to the pointed cut category carries central arrows to central arrows** for the carried
half-braidings. -/
theorem readingCutQf_central {X Y : (M).Completed} {bX : HalfBraiding X} {bY : HalfBraiding Y} {g : X ⟶ Y}
    (hg : CentralHom bX bY g) :
    CentralHom (cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (J)) bX))
      (cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (J)) bY))
      (ObjectProperty.homMk ((toKaroubi _).map ((CategoryTheory.Quotient.functor (closedOrbitRel (J))).map g))) :=
  cornerHalfBraiding_central (Dq) _ (CategoryTheory.Quotient.quotient_central (closedOrbitRel (J)) hg)

/-- **Central spanning points of the completed image are carried to central spanning points at the pointed cut
category** (Lemma 17.16): points of the completed image of a palette object, central for the half-braiding of the
unit and the completed carried half-braiding and spanning its points over the endomorphisms of the unit, give points
of its image at the pointed cut category central for the half-braiding of the unit and `readingCutHB`, spanning its
points over the endomorphisms of the unit. -/
theorem readingCut_unitSpan
    (hspan : ∃ (n : ℕ) (e : Fin n → (𝟙_ (M).Completed ⟶
        (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((inclusion (centralImage J') F).obj Z))))),
      (∀ i, CentralHom (𝟙_ (Center (M).Completed)).2
        (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
          (T := readingCutProjectionContractive K passageUnitary N)
          (cornerHalfBraiding (DC) (N.completedHalfBraiding (openedHalfBraiding J' F b t)))) (e i)) ∧
      ∀ u : 𝟙_ (M).Completed ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((inclusion (centralImage J') F).obj Z))),
        ∃ w : Fin n → (𝟙_ (M).Completed ⟶ 𝟙_ (M).Completed), u = ∑ i, w i ≫ e i) :
    ∃ (n : ℕ) (u : Fin n → (𝟙_ (OC) ⟶ (paletteOrbitCut K passageUnitary N S).obj Z)),
      (∀ i, CentralHom unitHB (readingCutHB K passageUnitary N S b t) (u i)) ∧
      ∀ x : 𝟙_ (OC) ⟶ (paletteOrbitCut K passageUnitary N S).obj Z,
        ∃ w : Fin n → (𝟙_ (OC) ⟶ 𝟙_ (OC)), x = ∑ i, w i ≫ u i := by
  obtain ⟨n, e, hc, hsp⟩ := hspan
  have hadd := readingCutQf_additive K passageUnitary N S
  have hu := readingCutUnit_halfBraiding K passageUnitary N S
  have hcen := fun i => centralHom_of_braiding_eq (fun U => (hu U).symm)
    (readingCutQf_central K passageUnitary N S (hc i))
  have hfull := fun x => readingCutQf_map_surjective K passageUnitary N S (X := 𝟙_ (M).Completed)
    (Y := (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((inclusion (centralImage J') F).obj Z)))) x
  have h := centralUnitSpan_transport (Qf) e hsp hfull hcen
  exact ⟨n, h⟩

/-- **Arrows from an image spanned on images are spanned** at the pointed cut category: when every image arrow from
`W = Qf L` to the image of a palette object is a sum of the arrows `e i`, each composed after an endomorphism of `W`,
so is every arrow, the functor to the pointed cut category being full. -/
theorem readingCut_fermionSpan {Wf : OC} {L : (M).Completed} (hF : Wf = (Qf).obj L) {n : ℕ}
    (e : Fin n → (Wf ⟶ (paletteOrbitCut K passageUnitary N S).obj Z))
    (hs : ∀ v : L ⟶
        (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((inclusion (centralImage J') F).obj Z))),
      ∃ c : Fin n → (Wf ⟶ Wf), eqToHom hF ≫ (Qf).map v = ∑ i, c i ≫ e i)
    (y : Wf ⟶ (paletteOrbitCut K passageUnitary N S).obj Z) : ∃ c : Fin n → (Wf ⟶ Wf), y = ∑ i, c i ≫ e i :=
  span_of_imageSpan (Qf) (L := L)
    (X := (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((inclusion (centralImage J') F).obj Z))))
    hF e hs (fun x => readingCutQf_map_surjective K passageUnitary N S x) y

end SymPlGH.Evaluation.Symmetric
