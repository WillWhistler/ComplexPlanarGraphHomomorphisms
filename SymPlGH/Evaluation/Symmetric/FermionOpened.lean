module

public import SymPlGH.Evaluation.Symmetric.FermionStructural
public import SymPlGH.Evaluation.Symmetric.FermionPoints
public import SymPlGH.Evaluation.Symmetric.FermionTransport
public import SymPlGH.Evaluation.Symmetric.OpenedHalfBraiding
public import SymPlGH.Literature.CompactOpeningFunctorMonoidal
public import SymPlGH.Literature.CompactOpeningDaggerStructure

/-!
# The fermion in the opening of the palette with the extras

See Lemma 17.16 and Section 17. Let `X₁` be a neutral object of the structural category
whose image `A X₁` in the palette with the extras carries a half-braiding `c` that is the image of the braiding on
`A X₁` itself and transparent to the central image of the even part, and let `p₁` be an idempotent of the
structural opening on `X₁` with self-braiding `-1`. Its image `p'` in the opening of the palette with the extras has
self-passage `-1` for the half-braiding of the opening (`opened_selfPassage`): the comparison of the two openings
is monoidal with the tensor comparison of `A`, and carries the braiding of the structural opening to the image of
the braiding of `X₁`, which is `c` at `A X₁`. In a C⋆ norm on the opening, no nonzero arrow from the unit reaches
the summand cut by `p'` (`opened_pointFree`: a point has vanishing tensor square), and the two actions of the
endomorphisms of the unit agree on `A X₁` (`opened_unitEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u w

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

/-- The monoidal structure on `O`. -/
local instance fermionOpStrMonoidal : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionOpStrPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionOpStrLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- The braiding on `O`. -/
local instance fermionOpStrBraided : BraidedCategory (O) :=
  braidedOpenedOfNeutral (J) F T (GradeProjectors.evenCenter_neutral D T) (D.evenCenter_passage T)
/-- The monoidal structure on `OP`. -/
local instance fermionOpPalMonoidal : MonoidalCategory (OP) := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance fermionOpPalPreadditive : MonoidalPreadditive (OP) := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance fermionOpPalLinear : MonoidalLinear ℂ (OP) := monoidal_opened_linear J' F

include passage in
/-- **The image of an idempotent with self-braiding `-1` has self-passage `-1` in the opening of the palette with
the extras**, for the half-braiding of the opening. -/
theorem opened_selfPassage {X₁ : C} (c : HalfBraiding (A.obj X₁))
    (hold : (c.β (A.obj X₁)).hom = Functor.LaxMonoidal.μ A X₁ X₁ ≫ A.map (β_ X₁ X₁).hom ≫
      Functor.OplaxMonoidal.δ A X₁ X₁)
    (transparent : ∀ B, (centralPassage J' B (A.obj X₁)).inv = (c.β ((centralImage J').obj B)).hom)
    {p₁ : (src).obj X₁ ⟶ (src).obj X₁}
    (sign : (p₁ ⊗ₘ p₁) ≫ (β_ ((src).obj X₁) ((src).obj X₁)).hom = -(p₁ ⊗ₘ p₁)) :
    (((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) ⊗ₘ (H).map p₁) ≫
      ((openedHalfBraiding J' F c transparent).β ((srcP).obj (A.obj X₁))).hom = -((H).map p₁ ⊗ₘ (H).map p₁) := by
  let := mapOpenedMonoidal A (J) J' F τ passage
  have m := map_tensor_sign (H) p₁ (β_ ((src).obj X₁) ((src).obj X₁)).hom sign
  have hβ : (H).map (β_ ((src).obj X₁) ((src).obj X₁)).hom = (srcP).map (A.map (β_ X₁ X₁).hom) :=
    mapHom_source A τ (β_ X₁ X₁).hom
  have e : Functor.LaxMonoidal.μ (H) ((src).obj X₁) ((src).obj X₁) ≫
      (H).map (β_ ((src).obj X₁) ((src).obj X₁)).hom ≫ Functor.OplaxMonoidal.δ (H) ((src).obj X₁) ((src).obj X₁) =
      ((openedHalfBraiding J' F c transparent).β ((srcP).obj (A.obj X₁))).hom := by
    refine (congrArg (fun k => Functor.LaxMonoidal.μ (H) ((src).obj X₁) ((src).obj X₁) ≫ k ≫
      Functor.OplaxMonoidal.δ (H) ((src).obj X₁) ((src).obj X₁)) hβ).trans ?_
    change (srcP).map (Functor.LaxMonoidal.μ A X₁ X₁) ≫ (srcP).map (A.map (β_ X₁ X₁).hom) ≫
      (srcP).map (Functor.OplaxMonoidal.δ A X₁ X₁) = (srcP).map (c.β (A.obj X₁)).hom
    rw [hold, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rw [e] at m
  exact m

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : SymPlGH.ComplexDagger.CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger)

include passage N in
/-- **No nonzero arrow from the unit reaches the image of a summand with self-braiding `-1`** (Lemma 17.16). -/
theorem opened_pointFree {X₁ : C} (c : HalfBraiding (A.obj X₁))
    (hold : (c.β (A.obj X₁)).hom = Functor.LaxMonoidal.μ A X₁ X₁ ≫ A.map (β_ X₁ X₁).hom ≫
      Functor.OplaxMonoidal.δ A X₁ X₁)
    (transparent : ∀ B, (centralPassage J' B (A.obj X₁)).inv = (c.β ((centralImage J').obj B)).hom)
    {p₁ : (src).obj X₁ ⟶ (src).obj X₁} (hp₁ : p₁ ≫ p₁ = p₁)
    (sign : (p₁ ⊗ₘ p₁) ≫ (β_ ((src).obj X₁) ((src).obj X₁)).hom = -(p₁ ⊗ₘ p₁))
    (u : 𝟙_ (OP) ⟶ (srcP).obj (A.obj X₁)) :
    u ≫ ((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) = 0 := by
  let Z : OP := (srcP).obj (A.obj X₁)
  let p' : Z ⟶ Z := (H).map p₁
  have hp' : p' ≫ p' = p' := by
    change (H).map p₁ ≫ (H).map p₁ = (H).map p₁
    rw [← CategoryTheory.Functor.map_comp, hp₁]
  have bsign : (p' ⊗ₘ p') ≫ ((openedHalfBraiding J' F c transparent).β Z).hom = -(p' ⊗ₘ p') :=
    opened_selfPassage D T F A J' τ passage c hold transparent sign
  have idem : (u ≫ p') ≫ p' = u ≫ p' := by
    rw [Category.assoc, hp']
  exact eq_zero_of_tensor_self_eq_zero (daggerMonoidalOpened Kf passageUnitary) N
    (halfBraiding_point_tensor_eq_zero (openedHalfBraiding J' F c transparent) bsign idem)

/-- **The two actions of the endomorphisms of the unit agree on the image of a transparent half-braided object.** -/
theorem opened_unitEnd {X₁ : C} (c : HalfBraiding (A.obj X₁))
    (transparent : ∀ B, (centralPassage J' B (A.obj X₁)).inv = (c.β ((centralImage J').obj B)).hom)
    (e : 𝟙_ (OP) ⟶ 𝟙_ (OP)) :
    leftUnitEnd ((srcP).obj (A.obj X₁)) e = rightUnitEnd ((srcP).obj (A.obj X₁)) e :=
  halfBraiding_unitEnd (openedHalfBraiding J' F c transparent) e

end SymPlGH.CompactOpening
