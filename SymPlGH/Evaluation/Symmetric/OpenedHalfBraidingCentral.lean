module

public import SymPlGH.Evaluation.Symmetric.OpenedHalfBraiding

/-!
# Central arrows of the opening

See Section 17. Let `X` and `Y` be ambient
objects with half-braidings transparent to the central image, so that their inclusions carry half-braidings in the
opening (`openedHalfBraiding`). A pure arrow `[s, x]_A : X → Y` of the opening whose coefficient
`s : I(A) ⊗ X → Y` is a morphism of the centre, from the tensor of the central object `J(A)` with `(X, hb_X)` to
`(Y, hb_Y)`, commutes with the two half-braidings in the opening (`openedHalfBraiding_central_of`): the right whisker
and the half-braiding of `Y` give the coefficient `(s ⊗ I_U) ≫ hb_Y`, the half-braiding of `X` and the left whisker
give the hexagon of `J(A)` and `hb_X` followed by `I_U ⊗ s`, and these agree because `s` is central. The arrows
commuting with the two half-braidings form a linear subspace (`openedCentral_add`, `openedCentral_smul`,
`openedCentral_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance openedHalfBraidingCentralMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F
/-- The tensor product on `Opened (centralImage J) F` is additive in each variable. -/
local instance openedHalfBraidingCentralPreadditive : MonoidalPreadditive (Opened (centralImage J) F) :=
  monoidal_opened_preadditive J F
/-- The tensor product on `Opened (centralImage J) F` is `ℂ`-linear in each variable. -/
local instance openedHalfBraidingCentralLinear : MonoidalLinear ℂ (Opened (centralImage J) F) :=
  monoidal_opened_linear J F

variable {X Y : C} (hbX : HalfBraiding X) (hbY : HalfBraiding Y)
  (tX : ∀ A, (centralPassage J A X).inv = (hbX.β ((centralImage J).obj A)).hom)
  (tY : ∀ A, (centralPassage J A Y).inv = (hbY.β ((centralImage J).obj A)).hom)

/-- An arrow of the opening commutes with the half-braidings of its source and target. -/
def OpenedCentral (g : (inclusion (centralImage J) F).obj X ⟶ (inclusion (centralImage J) F).obj Y) : Prop :=
  ∀ U : Opened (centralImage J) F, (g ▷ U) ≫ ((openedHalfBraiding J F hbY tY).β U).hom =
    ((openedHalfBraiding J F hbX tX).β U).hom ≫ (U ◁ g)

/-- **A pure arrow with a central coefficient passes the half-braidings** (Section 17), on representatives. -/
theorem pure_central {A : S} (s : (centralImage J).obj A ⊗ X ⟶ Y)
    (hs : ∀ U, (s ▷ U) ≫ (hbY.β U).hom = ((α_ ((centralImage J).obj A) X U).hom ≫
      ((centralImage J).obj A ◁ (hbX.β U).hom) ≫ (α_ ((centralImage J).obj A) U X).inv ≫
        ((centralPassage J A U).hom ▷ X) ≫ (α_ U ((centralImage J).obj A) X).hom) ≫ (U ◁ s))
    (x : F.obj A) (U : C) :
    comp (rightWhisker U (of (I := centralImage J) (F := F) A s x)) (source (hbY.β U).hom) =
      comp (source (hbX.β U).hom) (leftWhisker J U (of (I := centralImage J) (F := F) A s x)) := by
  simp only [rightWhisker_of, leftWhisker_of, comp_of_source, comp_source_of]
  congr 1
  simp only [leftCoefficient, leftRoute, Category.assoc]
  rw [hs U]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **A pure arrow with a central coefficient is central in the opening** (Section 17). -/
theorem openedHalfBraiding_central_of {A : S} (s : (centralImage J).obj A ⊗ X ⟶ Y)
    (hs : ∀ U, (s ▷ U) ≫ (hbY.β U).hom = ((α_ ((centralImage J).obj A) X U).hom ≫
      ((centralImage J).obj A ◁ (hbX.β U).hom) ≫ (α_ ((centralImage J).obj A) U X).inv ≫
        ((centralPassage J A U).hom ▷ X) ≫ (α_ U ((centralImage J).obj A) X).hom) ≫ (U ◁ s))
    (x : F.obj A) :
    OpenedCentral J F hbX hbY tX tY (of (I := centralImage J) (F := F) A s x) :=
  fun U => pure_central J F hbX hbY s hs x U

/-- The coefficient condition of `openedHalfBraiding_central_of` for a morphism of the centre. -/
theorem centerHom_coefficient {A : S} (s : J.obj A ⊗ (show Center C from ⟨X, hbX⟩) ⟶ (show Center C from ⟨Y, hbY⟩))
    (U : C) : (s.f ▷ U) ≫ (hbY.β U).hom = ((α_ ((centralImage J).obj A) X U).hom ≫
      ((centralImage J).obj A ◁ (hbX.β U).hom) ≫ (α_ ((centralImage J).obj A) U X).inv ≫
        ((centralPassage J A U).hom ▷ X) ≫ (α_ U ((centralImage J).obj A) X).hom) ≫ (U ◁ s.f) :=
  s.comm U

/-- Central maps of the opening are closed under sums. -/
theorem openedCentral_add {g g' : (inclusion (centralImage J) F).obj X ⟶ (inclusion (centralImage J) F).obj Y}
    (hg : OpenedCentral J F hbX hbY tX tY g) (hg' : OpenedCentral J F hbX hbY tX tY g') :
    OpenedCentral J F hbX hbY tX tY (g + g') := by
  intro U
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add, hg U, hg' U]

/-- The zero map of the opening is central. -/
theorem openedCentral_zero : OpenedCentral J F hbX hbY tX tY 0 := by
  intro U
  rw [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
    Limits.comp_zero]

end SymPlGH.CompactOpening
