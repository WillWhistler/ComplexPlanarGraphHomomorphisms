module

public import SymPlGH.Evaluation.Symmetric.CodeCurl

/-!
# The dagger curl of a unit component

See Section 17. On a unit component, with the transported
duals and the component dagger, the curl of the image of a range is the image of its opened curl
(`componentCurl_obj`). Every arrow of the component is the image of an arrow of the first opening,
so the curl is a natural endomorphism of the identity when the sector curls are trivial
(`componentCurlTwist`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal
    componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid

local notation "inc" => inclusion (centralImage K.J) K.fib

/-- The dagger curl of an object of a unit component. -/
abbrev componentCurl (X : K.Component χ) : X ⟶ X :=
  rightTensorCurl (η_ X Xᘁ) ((K.componentDagger χ).adjoint (η_ X Xᘁ)) (β_ X X).hom

set_option maxHeartbeats 700000 in
/-- **The curl of a range in a unit component is the image of its opened curl.** -/
theorem componentCurl_obj (X : Φ.Ranges) :
    componentCurl χ ((toComponent χ).obj X) = (toComponent χ).map ((inc).map (rangeCurl X)) := by
  let _ := toComponentMonoidal χ
  let X' : K.Opened₁ := X
  let cup := η_ X' (X'ᘁ)
  let cap := K.openedDagger.adjoint cup
  have mapped := map_rightTensorCurl (toComponent χ) cup cap (β_ X' X').hom
  rw [← K.openedCurl_source X]
  change _ = (toComponent χ).map (rightTensorCurl cup cap (β_ X' X').hom)
  rw [mapped]
  change rightTensorCurl (𝟙 _ ≫ (toComponent χ).map cup ≫ 𝟙 _)
      ((K.componentDagger χ).adjoint (𝟙 _ ≫ (toComponent χ).map cup ≫ 𝟙 _))
      (β_ ((toComponent χ).obj X') ((toComponent χ).obj X')).hom =
    rightTensorCurl (𝟙 _ ≫ (toComponent χ).map cup ≫ 𝟙 _) (𝟙 _ ≫ (toComponent χ).map cap ≫ 𝟙 _)
      (𝟙 _ ≫ (β_ ((toComponent χ).obj X') ((toComponent χ).obj X')).hom ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id]
  rfl

set_option maxHeartbeats 500000 in
/-- **The curl of a unit component is natural** when the sector curls are trivial. -/
theorem componentCurl_natural (sectorCurl : K.SectorCurl) {X Y : K.Component χ} (f : X ⟶ Y) :
    f ≫ componentCurl χ Y = componentCurl χ X ≫ f := by
  obtain ⟨g, rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) f
  have e := congrArg (toComponent χ).map (K.openedCurl_natural sectorCurl g)
  have m1 := (toComponent χ).map_comp g ((inclusion (centralImage K.J) K.fib).map (rangeCurl Y.as))
  have m2 := (toComponent χ).map_comp ((inclusion (centralImage K.J) K.fib).map (rangeCurl X.as)) g
  have cX := componentCurl_obj χ X.as
  have cY := componentCurl_obj χ Y.as
  exact (congrArg ((toComponent χ).map g ≫ ·) cY).trans ((m1.symm.trans (e.trans m2)).trans
    (congrArg (· ≫ (toComponent χ).map g) cX.symm))

set_option maxHeartbeats 300000 in
/-- **The curl of a unit component is balanced.** -/
theorem componentCurl_balanced (X Y : K.Component χ) :
    componentCurl χ (X ⊗ Y) = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
      (componentCurl χ X ⊗ₘ componentCurl χ Y) := by
  have cXY := componentCurl_obj χ (X.as ⊗ Y.as)
  have cX := componentCurl_obj χ X.as
  have cY := componentCurl_obj χ Y.as
  have bal := congrArg (fun f => (toComponent χ).map ((inc).map f))
    (Φ.range_curl_balanced X.as Y.as)
  have tens : (toComponent χ).map ((inc).map (rangeCurl X.as ⊗ₘ rangeCurl Y.as)) =
      (toComponent χ).map ((inc).map (rangeCurl X.as)) ⊗ₘ
        (toComponent χ).map ((inc).map (rangeCurl Y.as)) := by
    exact (congrArg (toComponent χ).map
      (tensorArrow_source (F := K.fib) K.J (rangeCurl X.as) (rangeCurl Y.as)).symm).trans
      (CategoryTheory.Quotient.quotient_map_tensorHom (r := (toExtended χ).homRel) _ _).symm
  simp only [Functor.map_comp] at bal
  refine cXY.trans (bal.trans ?_)
  rw [tens, ← cX, ← cY]
  rfl

/-- **The curl twist of a unit component.** -/
def componentCurlTwist (sectorCurl : K.SectorCurl) : 𝟭 (K.Component χ) ⟶ 𝟭 (K.Component χ) where
  app X := componentCurl χ X
  naturality _ _ f := componentCurl_natural χ sectorCurl f

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
