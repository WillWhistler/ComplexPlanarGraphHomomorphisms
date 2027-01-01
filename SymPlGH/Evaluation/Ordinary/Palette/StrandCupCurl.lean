module

public import SymPlGH.Evaluation.Ordinary.Palette.CupTransport
public import SymPlGH.Evaluation.Ordinary.Palette.ProjectionLift
public import SymPlGH.Evaluation.Symmetric.RangeCurlRead
public import SymPlGH.Evaluation.Symmetric.PaletteCurlSquare
public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor

/-!
# The native cup of the strand and its curl in the palettes

Lemmas 17.15 and 17.16.

The native cup of the strand range pairs the coordinates of the strand by the native pairing of the strand letter, so
its Gram matrix is the identity and its curl with the adjoint cap is the curl of the strand range
(`strandCup_curl`), unitary when the curl of the strand letter is (`strandCup_curl_unitary`).

The unitarity of this curl is carried to the palette in three steps. In a transparent opening by a dagger fibre the
curl of the representative of a cup is the representative of the curl (`opened_source_mixedCurl`), so the curl of the
representative of the native cup of the strand is unitary (`opened_source_curl_unitary`,
`openedStrandCup_curl_unitary`). The projection onto a unit component and the inclusion of the component into its
palette are dagger tensor functors carrying the self-braiding (`toComponent_daggerTensor`,
`toComponent_braiding_self`, `projectionIncl_braiding_self`), so the curl of the native cup of the strand stays
unitary in the component (`componentStrandCup_curl_unitary`) and in the palette (`paletteStrandCup_curl_unitary`).

The inclusion of the palette into the palette with the extras is a dagger tensor functor
(`paletteInclusion_daggerTensor`). The palette object of a component object, included in the palette with the extras,
is identified with its reading with the extras by the identity corner (`paletteFullIso`), a unitary, and through these
corners the inclusion carries the cup of a component object to its cup read with the extras
(`paletteInclusion_cup`, `paletteInclusion_cup_corner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Tensor.Opening
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix

/-! ## The curl of the native cup of the strand -/

section Ranges

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- **The curl of the native cup of the strand is the curl of the strand range**: the Gram matrix of the native cup
is the identity, the projection of the strand range. -/
theorem strandCup_curl :
    mixedCurl (strandCup Φ) (Φ.rangeDagger.adjoint (strandCup Φ)) = rangeCurl Φ.strandRange := by
  apply TypedFamily.rread_injective
  have gram : cupGram (J := Word.Index F₁.dim Φ.strandRange.obj.X.word)
      (D := Word.Index F₁.dim Φ.strandRange.obj.X.word) (Φ.rread (strandCup Φ)) =
      Obj.read Φ.strandRange.obj.p := by
    exact SymPlGH.Decision.Spaces.cupGram_coevM (Φ.duals.pair ())
  exact (TypedFamily.rread_curl_of_cupGram (strandCup Φ) gram (β_ _ _).hom).trans
    (TypedFamily.rread_rangeCurl Φ.strandRange (β_ _ _).hom).symm

/-- **The curl of the native cup of the strand with its adjoint cap is unitary** when the curl of the strand letter
is. -/
theorem strandCup_curl_unitary (letter : Φ.LetterCurlUnitary) :
    mixedCurl (strandCup Φ) (Φ.rangeDagger.adjoint (strandCup Φ)) ≫
      Φ.rangeDagger.adjoint (mixedCurl (strandCup Φ) (Φ.rangeDagger.adjoint (strandCup Φ))) = 𝟙 _ := by
  rw [strandCup_curl]
  exact Φ.rangeCurl_unitary letter _

end Ranges

/-! ## Curls of trivial-sector representatives -/

section CurlCongr

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q]
  {d : MonoidalDagger Q}

/-- Unitarity of the curl of a cup with its adjoint cap passes along an equality of cups. -/
theorem curl_unitary_congr {X : Q} {c c' : 𝟙_ Q ⟶ X ⊗ X} (e : c = c')
    (h : mixedCurl c (d.adjoint c) ≫ d.adjoint (mixedCurl c (d.adjoint c)) = 𝟙 X) :
    mixedCurl c' (d.adjoint c') ≫ d.adjoint (mixedCurl c' (d.adjoint c')) = 𝟙 X := by
  subst e
  exact h

end CurlCongr

section OpenedCurl

universe uS vS uC vC

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S] {dS : MonoidalDagger S}
  {J : S ⥤ Center C} [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (pf : ∀ A Z, (centralPassage J A Z).hom = (β_ ((centralImage J).obj A) Z).hom)
  (pr : ∀ A Z, (centralPassage J A Z).inv = (β_ Z ((centralImage J).obj A)).hom)

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance openedCurlMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F
/-- The tensor product on `Opened (centralImage J) F` is additive in each variable. -/
local instance openedCurlPreadditive : MonoidalPreadditive (Opened (centralImage J) F) :=
  monoidal_opened_preadditive J F
/-- The tensor product on `Opened (centralImage J) F` is `ℂ`-linear in each variable. -/
local instance openedCurlLinear : MonoidalLinear ℂ (Opened (centralImage J) F) := monoidal_opened_linear J F

/-- **The curl of trivial-sector representatives is the representative of the curl** in a transparent opening: the
opening keeps the coherence maps and the braiding on representatives. -/
theorem opened_source_mixedCurl {X Y Z : C} (x : 𝟙_ C ⟶ Y ⊗ Z) (y : X ⊗ Z ⟶ 𝟙_ C) :
    letI := braidedOpened J F pf pr
    mixedCurl (C := Opened (centralImage J) F) ((inclusion (centralImage J) F).map x)
        ((inclusion (centralImage J) F).map y) =
      (inclusion (centralImage J) F).map (mixedCurl x y) := by
  let _ := braidedOpened J F pf pr
  change comp (source (I := centralImage J) (F := F) (ρ_ X).inv) (comp (leftWhisker J X (source x))
      (comp (source (α_ X Y Z).inv) (comp (rightWhisker Z (source (β_ X Y).hom))
        (comp (source (α_ Y X Z).hom) (comp (leftWhisker J Y (source y)) (source (ρ_ Y).hom)))))) =
    source (mixedCurl x y)
  simp only [leftWhisker_source, rightWhisker_source, source_comp]
  rfl

/-- **The curl of the representative of a cup with its adjoint cap is unitary** in a transparent opening by a dagger
fibre when the curl of the cup is unitary. -/
theorem opened_source_curl_unitary (Kd : DaggerFibre dS D (centralImage J) F)
    (pu : ∀ (A : S) (Z : C), D.adjoint (centralPassage J A Z).hom = (centralPassage J A Z).inv) {V : C}
    (ω : 𝟙_ C ⟶ V ⊗ V) (hθ : mixedCurl ω (D.adjoint ω) ≫ D.adjoint (mixedCurl ω (D.adjoint ω)) = 𝟙 V) :
    letI := braidedOpened J F pf pr
    mixedCurl ((inclusion (centralImage J) F).map ω)
        ((daggerMonoidalOpened Kd pu).adjoint ((inclusion (centralImage J) F).map ω)) ≫
      (daggerMonoidalOpened Kd pu).adjoint (mixedCurl ((inclusion (centralImage J) F).map ω)
        ((daggerMonoidalOpened Kd pu).adjoint ((inclusion (centralImage J) F).map ω))) =
      𝟙 ((inclusion (centralImage J) F).obj V) := by
  let _ := braidedOpened J F pf pr
  have hadj : ∀ {X Y : C} (f : X ⟶ Y), (daggerMonoidalOpened Kd pu).adjoint ((inclusion (centralImage J) F).map f) =
      (inclusion (centralImage J) F).map (D.adjoint f) := fun f => Kd.daggerOpened_source f
  have h1 : mixedCurl ((inclusion (centralImage J) F).map ω)
      ((daggerMonoidalOpened Kd pu).adjoint ((inclusion (centralImage J) F).map ω)) =
      (inclusion (centralImage J) F).map (mixedCurl ω (D.adjoint ω)) :=
    (congrArg (mixedCurl ((inclusion (centralImage J) F).map ω)) (hadj ω)).trans
      (opened_source_mixedCurl pf pr ω (D.adjoint ω))
  exact (congrArg₂ (· ≫ ·) h1 ((congrArg (daggerMonoidalOpened Kd pu).adjoint h1).trans (hadj _))).trans
    (((inclusion (centralImage J) F).map_comp _ _).symm.trans
      ((congrArg (inclusion (centralImage J) F).map hθ).trans ((inclusion (centralImage J) F).map_id _)))

end OpenedCurl

/-! ## The native cup of the strand in a unit component and in its palette -/

section Stages

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided

/-- **The curl of the native cup of the strand in the first opening is unitary** when the curl of the strand letter
is: it is the representative of the curl of the native cup of the strand range. -/
theorem openedStrandCup_curl_unitary (letter : Φ.LetterCurlUnitary) :
    mixedCurl ((inclusion (centralImage K.J) K.fib).map (strandCup Φ))
        (K.openedDagger.adjoint ((inclusion (centralImage K.J) K.fib).map (strandCup Φ))) ≫
      K.openedDagger.adjoint (mixedCurl ((inclusion (centralImage K.J) K.fib).map (strandCup Φ))
        (K.openedDagger.adjoint ((inclusion (centralImage K.J) K.fib).map (strandCup Φ)))) =
      𝟙 ((inclusion (centralImage K.J) K.fib).obj Φ.strandRange) :=
  opened_source_curl_unitary K.passage_forward K.passage_reverse K.daggerFibre K.passage_unitary (strandCup Φ)
    (strandCup_curl_unitary Φ letter)

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear toComponentMonoidal

/-- **The projection onto a unit component is a dagger tensor functor.** -/
theorem toComponent_daggerTensor : DaggerTensorFunctor K.openedDagger (K.componentDagger χ) (toComponent χ) where
  map_adjoint f := (componentDagger'_map χ f).symm
  μ_unitary _ _ := by
    change (K.componentDagger χ).adjoint (𝟙 _) = 𝟙 _
    exact (K.componentDagger χ).adjoint_id _
  ε_unitary := by
    change (K.componentDagger χ).adjoint (𝟙 _) = 𝟙 _
    exact (K.componentDagger χ).adjoint_id _

/-- **The projection onto a unit component carries the self-braiding of an object.** -/
theorem toComponent_braiding_self (X : K.Opened₁) :
    μ (toComponent χ) X X ≫ (toComponent χ).map (β_ X X).hom ≫ δ (toComponent χ) X X =
      (β_ ((toComponent χ).obj X) ((toComponent χ).obj X)).hom := by
  change 𝟙 _ ≫ (toComponent χ).map (β_ X X).hom ≫ 𝟙 _ = (toComponent χ).map (β_ X X).hom
  rw [Category.id_comp, Category.comp_id]

/-- The native cup of the strand in a unit component is the image of the native cup of the strand range. -/
theorem componentStrandCup_eq :
    ε (toComponent χ) ≫ (toComponent χ).map ((inclusion (centralImage K.J) K.fib).map (strandCup Φ)) ≫
        δ (toComponent χ) K.openedStrand K.openedStrand = K.inComponent χ (strandCup Φ) := by
  change 𝟙 _ ≫ K.inComponent χ (strandCup Φ) ≫ 𝟙 _ = K.inComponent χ (strandCup Φ)
  rw [Category.id_comp, Category.comp_id]

/-- The curl of the native cup of the strand in a unit component is unitary. -/
theorem componentStrandCup_curl_unitary (letter : Φ.LetterCurlUnitary) :
    mixedCurl (K.inComponent χ (strandCup Φ)) ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) ≫
      (K.componentDagger χ).adjoint (mixedCurl (K.inComponent χ (strandCup Φ))
        ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ)))) = 𝟙 ((toComponent χ).obj K.openedStrand) :=
  curl_unitary_congr (componentStrandCup_eq K χ) (mixedCurl_unitary_map (toComponent χ) (toComponent_daggerTensor K χ)
    ((inclusion (centralImage K.J) K.fib).map (strandCup Φ)) (toComponent_braiding_self K χ K.openedStrand)
    (openedStrandCup_curl_unitary K letter))

attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear paletteProjectionMonoidal
  projectionInclMonoidal

attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

/-- **The inclusion into the palette carries the self-braiding of a component object.** -/
theorem projectionIncl_braiding_self (X : K.Component χ) :
    μ (projectionIncl (K.componentDagger χ)) X X ≫ (projectionIncl (K.componentDagger χ)).map (β_ X X).hom ≫
        δ (projectionIncl (K.componentDagger χ)) X X =
      (β_ ((projectionIncl (K.componentDagger χ)).obj X) ((projectionIncl (K.componentDagger χ)).obj X)).hom := by
  apply DaggerKaroubi.underlying_injective
  change (IdempotentCompletion.includeTensorIso X X).hom.f ≫ (β_ X X).hom ≫
      (IdempotentCompletion.includeTensorIso X X).inv.f = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).hom
  rw [IdempotentCompletion.includeTensorIso_hom_f, IdempotentCompletion.includeTensorIso_inv_f, id_tensorHom_id,
    Category.id_comp, Category.comp_id]
  exact Category.id_comp _

/-- **The curl of the native cup of the strand in the palette is unitary** when the curl of the strand letter is. -/
theorem paletteStrandCup_curl_unitary (letter : Φ.LetterCurlUnitary) :
    mixedCurl (ε (projectionIncl (K.componentDagger χ)) ≫ (projectionIncl (K.componentDagger χ)).map
        (K.inComponent χ (strandCup Φ)) ≫ δ (projectionIncl (K.componentDagger χ))
          ((toComponent χ).obj K.openedStrand) ((toComponent χ).obj K.openedStrand))
        ((paletteDagger (χ := χ)).adjoint (ε (projectionIncl (K.componentDagger χ)) ≫
          (projectionIncl (K.componentDagger χ)).map (K.inComponent χ (strandCup Φ)) ≫
            δ (projectionIncl (K.componentDagger χ)) ((toComponent χ).obj K.openedStrand)
              ((toComponent χ).obj K.openedStrand))) ≫
      (paletteDagger (χ := χ)).adjoint (mixedCurl (ε (projectionIncl (K.componentDagger χ)) ≫
        (projectionIncl (K.componentDagger χ)).map (K.inComponent χ (strandCup Φ)) ≫
          δ (projectionIncl (K.componentDagger χ)) ((toComponent χ).obj K.openedStrand)
            ((toComponent χ).obj K.openedStrand))
        ((paletteDagger (χ := χ)).adjoint (ε (projectionIncl (K.componentDagger χ)) ≫
          (projectionIncl (K.componentDagger χ)).map (K.inComponent χ (strandCup Φ)) ≫
            δ (projectionIncl (K.componentDagger χ)) ((toComponent χ).obj K.openedStrand)
              ((toComponent χ).obj K.openedStrand)))) =
      𝟙 ((projectionIncl (K.componentDagger χ)).obj ((toComponent χ).obj K.openedStrand)) :=
  mixedCurl_unitary_map (projectionIncl (K.componentDagger χ)) (projectionIncl_daggerTensor (K.componentDagger χ))
    (K.inComponent χ (strandCup Φ)) (projectionIncl_braiding_self K χ _) (componentStrandCup_curl_unitary K χ letter)

end Stages

/-! ## The native cup of the strand in the palette with the extras -/

section Corner

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin} (χ : K.ComponentDatum)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
  projectionInclMonoidal toExtComponentMonoidal IdempotentCompletion.liftFunctorMonoidal

attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

/-- **The identity corner of a component object**, from its palette object included in the palette with the extras to
its reading with the extras. -/
def paletteFullIso (X : K.Component χ) :
    (paletteInclusion χ).obj ((projectionIncl (K.componentDagger χ)).obj X) ≅
      (projectionIncl (component₂Dagger χ)).obj ((toExtComponent χ).obj X) :=
  (projectionProperty (component₂Dagger χ).toComplexDagger).isoMk
    (IdempotentCompletion.cornerIso (Iso.refl _) (by
      change (toExtComponent χ).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [(toExtComponent χ).map_id]))

/-- The identity corner is unitary. -/
theorem paletteFullIso_adjoint (X : K.Component χ) :
    (paletteDagger₂ χ).adjoint (paletteFullIso χ X).hom = (paletteFullIso χ X).inv := by
  apply DaggerKaroubi.underlying_injective
  change (component₂Dagger χ).adjoint ((toExtComponent χ).map (𝟙 X) ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, (component₂Dagger χ).adjoint_id]

set_option maxHeartbeats 400000 in
/-- **The cup of a component object through the inclusion of palettes** is its cup read with the extras, through the
identity corners and the tensor comparison of the inclusion. -/
theorem paletteInclusion_cup (X : K.Component χ) (c : 𝟙_ (K.Component χ) ⟶ X ⊗ X) :
    ε (paletteInclusion χ) ≫ (paletteInclusion χ).map (ε (projectionIncl (K.componentDagger χ)) ≫
        (projectionIncl (K.componentDagger χ)).map c ≫ δ (projectionIncl (K.componentDagger χ)) X X) =
      (ε (projectionIncl (component₂Dagger χ)) ≫ (projectionIncl (component₂Dagger χ)).map ((toExtComponent χ).map c) ≫
        δ (projectionIncl (component₂Dagger χ)) ((toExtComponent χ).obj X) ((toExtComponent χ).obj X)) ≫
        ((paletteFullIso χ X).inv ⊗ₘ (paletteFullIso χ X).inv) ≫
        μ (paletteInclusion χ) _ _ := by
  apply DaggerKaroubi.underlying_injective
  have e1 : (ε (paletteInclusion χ)).hom.f = 𝟙 _ := paletteInclusion_ε_f
  have e2 : (μ (paletteInclusion χ) ((projectionIncl (K.componentDagger χ)).obj X)
      ((projectionIncl (K.componentDagger χ)).obj X)).hom.f =
      (toExtComponent χ).map (𝟙 X) ⊗ₘ (toExtComponent χ).map (𝟙 X) := paletteInclusion_μ_f _ _
  change (ε (paletteInclusion χ)).hom.f ≫
      (toExtComponent χ).map (𝟙 _ ≫ c ≫ (IdempotentCompletion.includeTensorIso X X).inv.f) =
    (𝟙 _ ≫ (toExtComponent χ).map c ≫ (IdempotentCompletion.includeTensorIso ((toExtComponent χ).obj X)
      ((toExtComponent χ).obj X)).inv.f) ≫ (((𝟙 _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ 𝟙 _)) ≫
      (μ (paletteInclusion χ) ((projectionIncl (K.componentDagger χ)).obj X)
        ((projectionIncl (K.componentDagger χ)).obj X)).hom.f)
  rw [e1, e2]
  simp only [IdempotentCompletion.includeTensorIso_inv_f, Category.id_comp, Category.comp_id, id_tensorHom_id,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]

/-- The inverse full palette isomorphism tensored with itself, followed by the isomorphism tensored
    with itself, is the identity. -/
theorem paletteFullIso_tensor_inv_hom (X : K.Component χ) :
    ((paletteFullIso χ X).inv ⊗ₘ (paletteFullIso χ X).inv) ≫ ((paletteFullIso χ X).hom ⊗ₘ (paletteFullIso χ X).hom) =
      𝟙 _ := by
  rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]

/-- **The cup of a component object through the inclusion of palettes, followed by the identity corners**, is its cup
read with the extras. -/
theorem paletteInclusion_cup_corner (X : K.Component χ) (c : 𝟙_ (K.Component χ) ⟶ X ⊗ X) :
    (ε (paletteInclusion χ) ≫ (paletteInclusion χ).map (ε (projectionIncl (K.componentDagger χ)) ≫
        (projectionIncl (K.componentDagger χ)).map c ≫ δ (projectionIncl (K.componentDagger χ)) X X) ≫
        δ (paletteInclusion χ) _ _) ≫ ((paletteFullIso χ X).hom ⊗ₘ (paletteFullIso χ X).hom) =
      ε (projectionIncl (component₂Dagger χ)) ≫ (projectionIncl (component₂Dagger χ)).map ((toExtComponent χ).map c) ≫
        δ (projectionIncl (component₂Dagger χ)) ((toExtComponent χ).obj X) ((toExtComponent χ).obj X) := by
  have h := paletteInclusion_cup χ X c
  rw [← Category.assoc (ε (paletteInclusion χ)), h]
  simp only [Category.assoc]
  rw [Functor.Monoidal.μ_δ_assoc, paletteFullIso_tensor_inv_hom, Category.comp_id]

/-- **The inclusion of palettes is a dagger tensor functor**: its comparisons are the images of the projections, which
are self-adjoint idempotents. -/
theorem paletteInclusion_daggerTensor :
    DaggerTensorFunctor (paletteDagger (χ := χ)) (paletteDagger₂ χ) (paletteInclusion χ) where
  map_adjoint f := paletteInclusion_map_adjoint χ f
  μ_unitary X Y := by
    apply adjoint_eq_inv_of_isometry
    apply DaggerKaroubi.underlying_injective
    have hp : (K.componentDagger χ).adjoint X.obj.p = X.obj.p := X.property
    have hq : (K.componentDagger χ).adjoint Y.obj.p = Y.obj.p := Y.property
    have hμ : DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (paletteInclusion χ) X Y).hom =
        (toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p := paletteInclusion_μ_f X Y
    have hsa : (component₂Dagger χ).adjoint ((toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p) =
        (toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p := by
      rw [DaggerKaroubi.adjoint_tensor, ← toExtComponent_adjoint, ← toExtComponent_adjoint, hp, hq]
    have hid : ((toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p) ≫
        ((toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p) =
        (toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p := by
      rw [tensorHom_comp_tensorHom, ← Functor.map_comp, ← Functor.map_comp, X.obj.idem, Y.obj.idem]
    change DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (paletteInclusion χ) X Y).hom ≫
        (component₂Dagger χ).adjoint (DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (paletteInclusion χ) X Y).hom) =
      (toExtComponent χ).map X.obj.p ⊗ₘ (toExtComponent χ).map Y.obj.p
    exact (congrArg₂ (fun a b => a ≫ b) hμ ((congrArg (component₂Dagger χ).adjoint hμ).trans hsa)).trans hid
  ε_unitary := by
    apply adjoint_eq_inv_of_isometry
    apply DaggerKaroubi.underlying_injective
    have he : DaggerKaroubi.underlying _ (Functor.Monoidal.εIso (paletteInclusion χ)).hom = 𝟙 _ :=
      paletteInclusion_ε_f
    change DaggerKaroubi.underlying _ (Functor.Monoidal.εIso (paletteInclusion χ)).hom ≫
        (component₂Dagger χ).adjoint (DaggerKaroubi.underlying _ (Functor.Monoidal.εIso (paletteInclusion χ)).hom) = 𝟙 _
    exact (congrArg₂ (fun a b => a ≫ b) he ((congrArg (component₂Dagger χ).adjoint he).trans
      ((component₂Dagger χ).adjoint_id _))).trans (Category.comp_id _)

end Corner

end SymPlGH.Evaluation.Ordinary.Palette
