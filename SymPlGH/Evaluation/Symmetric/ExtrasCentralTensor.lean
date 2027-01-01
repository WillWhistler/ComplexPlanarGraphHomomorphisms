module

public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor

/-!
# The tensor and the unit of central palette objects

See Lemma 17.16 and Section 17. For palette objects `P`, `P'` of total grade
one whose tensor product has total grade one, the tensor comparison of the inclusion of palettes is a morphism of the
centre from the tensor of the central objects `P`, `P'` of the palette with the extras to the central object `P ⊗ P'`
(`extrasCentralμ`): the passage of a tensor product is the hexagon of the passages (`cQ₂_tensor_left`), cut down by
the projections. The unit comparison is a morphism of the centre from the unit of the centre to the central unit
(`extrasCentralε`), the passage of the unit being the composite of the unitors (`cQ₂_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive toExtComponentMonoidal
  IdempotentCompletion.liftFunctorMonoidal

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G)

set_option maxHeartbeats 1000000 in
/-- **The tensor comparison of the inclusion of palettes is central** (Section 17): from the tensor of the central
objects `P` and `P'` to the central object `P ⊗ P'`. -/
def extrasCentralμ (P P' : UnitPalette χ) (hP : P.obj.p ≫ (G.grades.projection 1).app P.obj.X = P.obj.p)
    (hP' : P'.obj.p ≫ (G.grades.projection 1).app P'.obj.X = P'.obj.p)
    (hPP' : (P ⊗ P').obj.p ≫ (G.grades.projection 1).app (P ⊗ P').obj.X = (P ⊗ P').obj.p) :
    extrasCentral G hZ P hP ⊗ extrasCentral G hZ P' hP' ⟶ extrasCentral G hZ (P ⊗ P') hPP' where
  f := Functor.LaxMonoidal.μ (paletteInclusion χ) P P'
  comm U := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change ((Functor.LaxMonoidal.μ (paletteInclusion χ) P P').hom.f ⊗ₘ U.obj.p) ≫ hbQ₂ (P ⊗ P') U =
      (((((toExtComponent χ).map P.obj.p ⊗ₘ (toExtComponent χ).map P'.obj.p) ⊗ₘ U.obj.p) ≫ (α_ _ _ _).hom) ≫
          (((toExtComponent χ).map P.obj.p ⊗ₘ hbQ₂ P' U) ≫
          ((((toExtComponent χ).map P.obj.p ⊗ₘ (U.obj.p ⊗ₘ (toExtComponent χ).map P'.obj.p)) ≫ (α_ _ _ _).inv) ≫
          ((hbQ₂ P U ⊗ₘ (toExtComponent χ).map P'.obj.p) ≫
          (((U.obj.p ⊗ₘ (toExtComponent χ).map P.obj.p) ⊗ₘ (toExtComponent χ).map P'.obj.p) ≫ (α_ _ _ _).hom)))))
          ≫
        (U.obj.p ⊗ₘ (Functor.LaxMonoidal.μ (paletteInclusion χ) P P').hom.f)
    rw [paletteInclusion_μ_f]
    unfold hbQ₂
    have ct := cQ₂_tensor_left P.obj.p P'.obj.p G hZ hP P.obj.idem P.property hP' P'.obj.idem P'.property (ambU U)
    have key := corner_leftTensor_full (toExt_idem _ P.obj.idem) (toExt_idem _ P'.obj.idem)
      U.obj.idem (cQ₂_absorb_left _ P.obj.idem (ambU U)) (cQ₂_absorb_right _ P.obj.idem (ambU U))
      (hbQ₂_pass G hZ P hP U) (cQ₂_absorb_left _ P'.obj.idem (ambU U))
      (cQ₂_absorb_right _ P'.obj.idem (ambU U)) (hbQ₂_pass G hZ P' hP' U)
    have ct' : cQ₂ (P ⊗ P').obj.p (ambU U) =
        leftTensorPassageHom (cQ₂ P.obj.p (ambU U)) (cQ₂ P'.obj.p (ambU U)) := ct.symm
    rw [ct']
    simp only [Category.assoc]
    exact key

set_option maxHeartbeats 1000000 in
/-- **The unit comparison of the inclusion of palettes is central** (Section 17). -/
def extrasCentralε
    (h1 : (𝟙_ (UnitPalette χ)).obj.p ≫ (G.grades.projection 1).app (𝟙_ (UnitPalette χ)).obj.X =
      (𝟙_ (UnitPalette χ)).obj.p) :
    𝟙_ (Center (UnitPalette₂ χ)) ⟶ extrasCentral G hZ (𝟙_ (UnitPalette χ)) h1 where
  f := Functor.LaxMonoidal.ε (paletteInclusion χ)
  comm U := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change ((Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f ⊗ₘ U.obj.p) ≫
        hbQ₂ (𝟙_ (UnitPalette χ)) U =
      (((𝟙 (𝟙_ (Component₂ χ)) ⊗ₘ U.obj.p) ≫ (λ_ U.obj.X).hom) ≫ (U.obj.p ≫ (ρ_ U.obj.X).inv)) ≫
        (U.obj.p ⊗ₘ (Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f)
    rw [paletteInclusion_ε_f]
    unfold hbQ₂
    have key := corner_unit (C := Component₂ χ) (Z := objQ₂ (ambU U)) (q := U.obj.p) U.obj.idem
    rw [← cQ₂_unit (ambU U)] at key
    simp only [Category.assoc]
    exact key

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
