module

public import SymPlGH.Evaluation.Symmetric.CodeComponentPass
public import SymPlGH.Evaluation.Symmetric.OpenedPointsCopy
public import SymPlGH.Evaluation.Structural.OpenedPointCopy
public import SymPlGH.Evaluation.Structural.OpenedClosures

/-!
# The opened points of the code are copied and counted once by the code, with the extras

See Theorem 17.5 and Lemmas 17.16 and 17.24: for point states duplication is
used. In the first opening the opened points of the code range are copied by the coproduct
of the code range (`codeRangePoints_copy`, from `openedCodePoint_copy`) and read one by its counit
(`codeRangePoints_counit`, from `of_counit`). The change of ambient to the extended opening and a unitary
identification `v` of the code range with a range of the extras carry both facts to the opened points
`Extension.codePoints₂` (`copies_map`, `copies_iso`, `counit_map`, `counit_iso`). For a reading in the ranges with
the extras whose copy and counit of the code letter read as the coproduct and the counit of the code range carried
along `v` (`extCodeCopyAlong`, `extCodeCounitAlong`), the opened points are copied and read one by the reading in the
extended opening (`readingToOpened₂_copy`, `readingToOpened₂_counit`) and in the component with the extras
(`readingToComponent₂_copy`, `readingToComponent₂_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {E : Word Unit → Word Unit → Type}
  {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **The coproduct of the code range carried along `v`**, a map of the ranges with the extras. -/
def extCodeCopyAlong {Z : ExtRanges (extendAlphabet F₁ E t)} (v : (rangeInclusion E t Φ).obj (codeRange Φ Kin) ≅ Z) :
    Z ⟶ Z ⊗ Z :=
  v.inv ≫ ((rangeInclusion E t Φ).map (Φ.rangeDagger.adjoint (mulRange Φ Kin)) ≫
    (Functor.Monoidal.μIso (rangeInclusion E t Φ) (codeRange Φ Kin) (codeRange Φ Kin)).inv) ≫ (v.hom ⊗ₘ v.hom)

/-- **The counit of the code range carried along `v`**, a map of the ranges with the extras. -/
def extCodeCounitAlong {Z : ExtRanges (extendAlphabet F₁ E t)}
    (v : (rangeInclusion E t Φ).obj (codeRange Φ Kin) ≅ Z) : Z ⟶ 𝟙_ (ExtRanges (extendAlphabet F₁ E t)) :=
  v.inv ≫ ((rangeInclusion E t Φ).map (Φ.rangeDagger.adjoint (unitRange Φ Kin)) ≫
    (Functor.Monoidal.εIso (rangeInclusion E t Φ)).inv)

namespace CodeOpeningData

open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal

set_option maxHeartbeats 4000000 in
/-- **The opened points of the code range are copied by its coproduct** in the first opening (Section 17). -/
theorem codeRangePoints_copy (i : Fin (Fintype.card K.Point)) :
    K.codeRangePoints.pt i ≫ (inclusion (centralImage K.J) K.fib).map (Φ.rangeDagger.adjoint (mulRange Φ Kin)) =
      (λ_ (𝟙_ K.Opened₁)).inv ≫ (K.codeRangePoints.pt i ⊗ₘ K.codeRangePoints.pt i) := by
  change comp (comp (of (I := centralImage K.J) (F := K.fib) K.code (ρ_ _).hom
      (K.point ((Fintype.equivFin K.Point).symm i))) (source K.codeIso.hom))
      (source (Φ.rangeDagger.adjoint (mulRange Φ Kin))) =
    comp (source (λ_ (𝟙_ Φ.Ranges)).inv)
      (tensorArrow K.J (comp (of (I := centralImage K.J) (F := K.fib) K.code (ρ_ _).hom
          (K.point ((Fintype.equivFin K.Point).symm i))) (source K.codeIso.hom))
        (comp (of (I := centralImage K.J) (F := K.fib) K.code (ρ_ _).hom
          (K.point ((Fintype.equivFin K.Point).symm i))) (source K.codeIso.hom)))
  rw [comp_of_source]
  exact K.openedCodePoint_copy K.fib_comul_point _

set_option maxHeartbeats 4000000 in
/-- **The opened points of the code range are read one by its counit** in the first opening (Section 17). -/
theorem codeRangePoints_counit (i : Fin (Fintype.card K.Point)) :
    K.codeRangePoints.pt i ≫ (inclusion (centralImage K.J) K.fib).map (Φ.rangeDagger.adjoint (unitRange Φ Kin)) =
      𝟙 _ := by
  change comp (comp (of (I := centralImage K.J) (F := K.fib) K.code (ρ_ _).hom
      (K.point ((Fintype.equivFin K.Point).symm i))) (source K.codeIso.hom))
      (source (Φ.rangeDagger.adjoint (unitRange Φ Kin))) = source (𝟙 (𝟙_ Φ.Ranges))
  rw [comp_assoc, source_comp, comp_of_source, ← K.of_counit (𝟙_ Φ.Ranges) ((Fintype.equivFin K.Point).symm i)]
  congr 1
  rw [← rightUnitor_naturality, unitors_equal]

namespace Extension

variable {K} (X : K.Extension)

attribute [local instance] CompactOpening.inclusionMonoidal

set_option maxHeartbeats 4000000 in
/-- The `i`-th opened code point in the second opening is the mapped `i`-th code range point, after
    the unitor and followed by the inclusion of `v`. -/
theorem codePoints₂_pt_mapOf {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z)
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv) (i : Fin (Fintype.card K.Point)) :
    (X.codePoints₂ v hv).pt i =
      ((Functor.Monoidal.εIso X.mapO).hom ≫ X.mapO.map (K.codeRangePoints.pt i)) ≫ (ι₂ X).map v.hom :=
  rfl

/-- The tensorator of the inclusion followed by an image map. -/
theorem ι₂_μIso_comp {Y Y' W : X.Ambient} (g : Y ⊗ Y' ⟶ W) :
    (Functor.Monoidal.μIso (ι₂ X) Y Y').hom ≫ (ι₂ X).map g = (ι₂ X).map g := by
  rw [Functor.Monoidal.μIso_hom, ι₂_μ]
  erw [Category.id_comp]

/-- The unitor of the inclusion followed by an image map. -/
theorem ι₂_εIso_comp {W : X.Ambient} (g : 𝟙_ X.Ambient ⟶ W) :
    (Functor.Monoidal.εIso (ι₂ X)).hom ≫ (ι₂ X).map g = (ι₂ X).map g := by
  rw [Functor.Monoidal.εIso_hom]
  erw [Category.id_comp]

set_option maxHeartbeats 4000000 in
/-- The inclusion of the code copy along an isomorphism. -/
theorem ι₂_extCodeCopyAlong {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z) :
    (ι₂ X).map (extCodeCopyAlong v) =
      (ι₂ X).map v.inv ≫ (X.mapO.map ((inclusion (centralImage K.J) K.fib).map
        (Φ.rangeDagger.adjoint (mulRange Φ Kin))) ≫
          (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).inv) ≫
        ((ι₂ X).map v.hom ⊗ₘ (ι₂ X).map v.hom) := by
  have hs : X.mapO.map ((inclusion (centralImage K.J) K.fib).map (Φ.rangeDagger.adjoint (mulRange Φ Kin))) =
      (ι₂ X).map ((rangeInclusion X.E X.t Φ).map (Φ.rangeDagger.adjoint (mulRange Φ Kin))) :=
    mapHom_source (rangeInclusion X.E X.t Φ) X.τ (Φ.rangeDagger.adjoint (mulRange Φ Kin))
  have h1 : (ι₂ X).map (extCodeCopyAlong v) =
      (ι₂ X).map v.inv ≫ ((ι₂ X).map ((rangeInclusion X.E X.t Φ).map (Φ.rangeDagger.adjoint (mulRange Φ Kin))) ≫
        (ι₂ X).map (Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) (codeRange Φ Kin)).inv) ≫
          ((ι₂ X).map v.hom ⊗ₘ (ι₂ X).map v.hom) := by
    rw [extCodeCopyAlong, Functor.map_comp, Functor.map_comp, Functor.map_comp, ι₂_tensorHom]
    rfl
  exact h1.trans (congrArg (fun z => (ι₂ X).map v.inv ≫ z ≫ ((ι₂ X).map v.hom ⊗ₘ (ι₂ X).map v.hom))
    (congrArg₂ (· ≫ ·) hs.symm X.mapO_μIso_inv.symm))

set_option maxHeartbeats 4000000 in
/-- The inclusion of the code counit along an isomorphism. -/
theorem ι₂_extCodeCounitAlong {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z) :
    (ι₂ X).map (extCodeCounitAlong v) =
      (ι₂ X).map v.inv ≫ (X.mapO.map ((inclusion (centralImage K.J) K.fib).map
        (Φ.rangeDagger.adjoint (unitRange Φ Kin))) ≫ (Functor.Monoidal.εIso X.mapO).inv) := by
  have hs : X.mapO.map ((inclusion (centralImage K.J) K.fib).map (Φ.rangeDagger.adjoint (unitRange Φ Kin))) =
      (ι₂ X).map ((rangeInclusion X.E X.t Φ).map (Φ.rangeDagger.adjoint (unitRange Φ Kin))) :=
    mapHom_source (rangeInclusion X.E X.t Φ) X.τ (Φ.rangeDagger.adjoint (unitRange Φ Kin))
  have h1 : (ι₂ X).map (extCodeCounitAlong v) =
      (ι₂ X).map v.inv ≫ ((ι₂ X).map ((rangeInclusion X.E X.t Φ).map (Φ.rangeDagger.adjoint (unitRange Φ Kin))) ≫
        (ι₂ X).map (Functor.Monoidal.εIso (rangeInclusion X.E X.t Φ)).inv) := by
    rw [extCodeCounitAlong, Functor.map_comp, Functor.map_comp]
  have he : (ι₂ X).map (Functor.Monoidal.εIso (rangeInclusion X.E X.t Φ)).inv =
      (Functor.Monoidal.εIso X.mapO).inv := rfl
  exact h1.trans (congrArg (fun z => (ι₂ X).map v.inv ≫ z) (congrArg₂ (· ≫ ·) hs.symm he))

set_option maxHeartbeats 4000000 in
/-- **The opened points are copied by the reading of a copy of the code letter in the extended opening**
(Section 17), for a reading in the ranges with the extras whose copy reads as the coproduct of the code range carried
along `v`. -/
theorem readingToOpened₂_copy (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {ι' : Type}
    {A : Alphabet (Option ι')} (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A)
    (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv)
    (copy : A.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (hg : R.G copy = extCodeCopyAlong v ≫ (R.e (.letter none) (.letter none)).inv)
    (i : Fin (Fintype.card K.Point)) :
    (X.codePoints₂ v hv).pt i ≫ (X.readingToOpened₂ D₁ c R).G copy =
      (λ_ (𝟙_ X.Opened₂)).inv ≫ ((X.codePoints₂ v hv).pt i ⊗ₘ (X.codePoints₂ v hv).pt i) ≫
        ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).inv := by
  have hq := copies_map X.mapO (K.codeRangePoints.pt i) _ (K.codeRangePoints_copy i)
  have hu := copies_iso _ _ hq ((ι₂ X).mapIso v)
  have hG : (X.readingToOpened₂ D₁ c R).G copy =
      (((ι₂ X).mapIso v).inv ≫ (X.mapO.map ((inclusion (centralImage K.J) K.fib).map
        (Φ.rangeDagger.adjoint (mulRange Φ Kin))) ≫
          (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).inv) ≫
        (((ι₂ X).mapIso v).hom ⊗ₘ ((ι₂ X).mapIso v).hom)) ≫
          ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).inv :=
    (congrArg (ι₂ X).map hg).trans ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (X.ι₂_extCodeCopyAlong v) (X.ι₂_μIso_comp _).symm))
  have hu' : (X.codePoints₂ v hv).pt i ≫ (((ι₂ X).mapIso v).inv ≫ (X.mapO.map ((inclusion (centralImage K.J) K.fib).map
        (Φ.rangeDagger.adjoint (mulRange Φ Kin))) ≫
          (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).inv) ≫
        (((ι₂ X).mapIso v).hom ⊗ₘ ((ι₂ X).mapIso v).hom)) =
      (λ_ (𝟙_ X.Opened₂)).inv ≫ ((X.codePoints₂ v hv).pt i ⊗ₘ (X.codePoints₂ v hv).pt i) := hu
  rw [hG]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).inv) hu').trans
      (Category.assoc _ _ _))

set_option maxHeartbeats 4000000 in
/-- **The opened points are read one by the reading of a counit of the code letter in the extended opening**
(Section 17), for a reading in the ranges with the extras whose counit reads as the counit of the code range carried
along `v`. -/
theorem readingToOpened₂_counit (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {ι' : Type}
    {A : Alphabet (Option ι')} (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A)
    (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv)
    (counit : A.homSpan (.letter none) .empty) (hg : R.G counit = extCodeCounitAlong v ≫ R.e₀.inv)
    (i : Fin (Fintype.card K.Point)) :
    (X.codePoints₂ v hv).pt i ≫ (X.readingToOpened₂ D₁ c R).G counit = (X.readingToOpened₂ D₁ c R).e₀.inv := by
  have hq := counit_map X.mapO (K.codeRangePoints.pt i) _ (K.codeRangePoints_counit i)
  have hu := counit_iso _ _ hq ((ι₂ X).mapIso v)
  have hG : (X.readingToOpened₂ D₁ c R).G counit =
      (((ι₂ X).mapIso v).inv ≫ (X.mapO.map ((inclusion (centralImage K.J) K.fib).map
        (Φ.rangeDagger.adjoint (unitRange Φ Kin))) ≫ (Functor.Monoidal.εIso X.mapO).inv)) ≫
          (X.readingToOpened₂ D₁ c R).e₀.inv :=
    (congrArg (ι₂ X).map hg).trans ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (X.ι₂_extCodeCounitAlong v) (X.ι₂_εIso_comp _).symm))
  rw [hG, X.codePoints₂_pt_mapOf v hv i, ← Category.assoc]
  exact (congrArg (· ≫ (X.readingToOpened₂ D₁ c R).e₀.inv) hu).trans (Category.id_comp _)

end Extension

variable {K} (χ : K.ComponentDatum)

attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal

set_option maxHeartbeats 4000000 in
/-- **Copies at the opened points in the extended opening pass to the component with the extras.** -/
theorem readingToComponent₂_copy (D₁ : LetterDuals F₁) {ι' : Type} {A : Alphabet (Option ι')}
    (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)) A)
    (v : (rangeInclusion χ.ext.E χ.ext.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)).adjoint v.hom = v.inv)
    (copy : A.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (hcopy : ∀ i, (χ.ext.codePoints₂ v hv).pt i ≫ (χ.ext.readingToOpened₂ D₁ χ.char R).G copy =
      (λ_ _).inv ≫ ((χ.ext.codePoints₂ v hv).pt i ⊗ₘ (χ.ext.codePoints₂ v hv).pt i) ≫
        ((χ.ext.readingToOpened₂ D₁ χ.char R).e (.letter none) (.letter none)).inv)
    (i : Fin (Fintype.card K.Point)) :
    (componentCodePoints χ v hv).pt i ≫ (readingToComponent₂ χ D₁ R).G copy =
      (λ_ _).inv ≫ ((componentCodePoints χ v hv).pt i ⊗ₘ (componentCodePoints χ v hv).pt i) ≫
        ((readingToComponent₂ χ D₁ R).e (.letter none) (.letter none)).inv := by
  unfold readingToComponent₂ componentCodePoints
  exact (χ.ext.readingToOpened₂ D₁ χ.char R).copy_comp (toComponent₂ χ)
    (toComponent₂_daggerTensor χ).map_adjoint (toComponent₂_daggerTensor χ).μ_unitary
    (toComponent₂_daggerTensor χ).ε_unitary
    (fun f h => by
      have hn := (toComponent₂_map_eq_zero_iff χ _).mp h
      have h0 := Extension.ι₂_isNull_eq_zero χ.ext D₁ χ.char _ hn
      change (Extension.ι₂ χ.ext).map (R.G f) = 0
      rw [h0, Functor.map_zero])
    (χ.ext.codePoints₂ v hv) copy hcopy i

set_option maxHeartbeats 4000000 in
/-- **Counits at the opened points in the extended opening pass to the component with the extras.** -/
theorem readingToComponent₂_counit (D₁ : LetterDuals F₁) {ι' : Type} {A : Alphabet (Option ι')}
    (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)) A)
    (v : (rangeInclusion χ.ext.E χ.ext.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)).adjoint v.hom = v.inv)
    (counit : A.homSpan (.letter none) .empty)
    (hcounit : ∀ i, (χ.ext.codePoints₂ v hv).pt i ≫ (χ.ext.readingToOpened₂ D₁ χ.char R).G counit =
      (χ.ext.readingToOpened₂ D₁ χ.char R).e₀.inv)
    (i : Fin (Fintype.card K.Point)) :
    (componentCodePoints χ v hv).pt i ≫ (readingToComponent₂ χ D₁ R).G counit =
      (readingToComponent₂ χ D₁ R).e₀.inv := by
  unfold readingToComponent₂ componentCodePoints
  exact (χ.ext.readingToOpened₂ D₁ χ.char R).counit_comp (toComponent₂ χ)
    (toComponent₂_daggerTensor χ).map_adjoint (toComponent₂_daggerTensor χ).μ_unitary
    (toComponent₂_daggerTensor χ).ε_unitary
    (fun f h => by
      have hn := (toComponent₂_map_eq_zero_iff χ _).mp h
      have h0 := Extension.ι₂_isNull_eq_zero χ.ext D₁ χ.char _ hn
      change (Extension.ι₂ χ.ext).map (R.G f) = 0
      rw [h0, Functor.map_zero])
    (χ.ext.codePoints₂ v hv) counit hcounit i

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
