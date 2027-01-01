module

public import SymPlGH.Evaluation.Symmetric.ExtrasCenter
public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Literature.CompactOpeningFunctorMonoidal

/-!
# The central functor of the plus part into the palette with the extras

See Lemma 17.16: a larger category `𝒞` contains `𝒟` and has the indicated central functor from
`ℰ`. The objects of the plus part `ℰ` of the palette of a unit
component have total grade one, so their inclusions in the palette with the extras are central
(ExtrasCenter). This gives a braided functor `extrasJ` from `ℰ` into the centre of the palette
with the extras, whose comparisons are those of the inclusion of `ℰ` (`extrasJCore`): the
half-braiding of a tensor product is the hexagon of the half-braidings and that of the unit is the
composite of the unitors (`corner_leftTensor_full`, `corner_unit`). Its central image is the
inclusion of `ℰ` (`extrasτ`, monoidal), it intertwines the sector passages (`extras_passage`) and
its half-braidings are unitary. These are the inputs `J'`, `τ`, `passage`, `palettePassage` of the
opening of the palette with the extras by `ℰ` (`ExtrasCenter`, `extrasCenter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

section CornerTensor

variable {C : Type*} [Category C] [MonoidalCategory C] {X X' Z : C} {e : X ⟶ X} {e' : X' ⟶ X'}
  {q : Z ⟶ Z} {c : X ⊗ Z ⟶ Z ⊗ X} {c' : X' ⊗ Z ⟶ Z ⊗ X'}

/-- The hexagon passage of corners is the corner of the hexagon passage. -/
theorem corner_leftTensor (hq : q ≫ q = q) (hC' : PassesHom X' c' c' q) :
    ((X ⊗ X') ◁ q) ≫ leftTensorPassageHom c c' =
      leftTensorPassageHom ((X ◁ q) ≫ c) ((X' ◁ q) ≫ c') := by
  unfold PassesHom at hC'
  unfold leftTensorPassageHom
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_right_assoc, ← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc X c' (q ▷ X'), ← hC',
    MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (X ⊗ X') q q, hq]

/-- The left tensor of two passages absorbs the tensor product of the idempotents they absorb. -/
theorem leftTensorPassageHom_absorb (hA : (e ▷ Z) ≫ c = c) (hA' : (e' ▷ Z) ≫ c' = c') :
    ((e ⊗ₘ e') ▷ Z) ≫ leftTensorPassageHom c c' = leftTensorPassageHom c c' := by
  have h := leftTensorPassageHom_proj e e' c c'
  unfold projPassage at h
  rw [hA, hA'] at h
  exact h.symm

/-- The hexagon of corners with the projections of the associators. -/
theorem corner_leftTensor_full (he : e ≫ e = e) (he' : e' ≫ e' = e') (hq : q ≫ q = q)
    (hA : (e ▷ Z) ≫ c = c) (hB : c ≫ (Z ◁ e) = c) (hC : PassesHom X c c q)
    (hA' : (e' ▷ Z) ≫ c' = c') (hB' : c' ≫ (Z ◁ e') = c') (hC' : PassesHom X' c' c' q) :
    ((e ⊗ₘ e') ⊗ₘ q) ≫ ((X ⊗ X') ◁ q) ≫ leftTensorPassageHom c c' =
      ((e ⊗ₘ e') ⊗ₘ q) ≫ (α_ X X' Z).hom ≫ (e ⊗ₘ ((X' ◁ q) ≫ c')) ≫ (e ⊗ₘ (q ⊗ₘ e')) ≫
        (α_ X Z X').inv ≫ (((X ◁ q) ≫ c) ⊗ₘ e') ≫ ((q ⊗ₘ e) ⊗ₘ e') ≫ (α_ Z X X').hom ≫
          (q ⊗ₘ (e ⊗ₘ e')) := by
  have hWr : ((X ◁ q) ≫ c) ≫ (q ⊗ₘ e) = (X ◁ q) ≫ c := corner_absorb_right hq hB hC
  have hW'r : ((X' ◁ q) ≫ c') ≫ (q ⊗ₘ e') = (X' ◁ q) ≫ c' := corner_absorb_right hq hB' hC'
  have hW'l : (e' ⊗ₘ q) ≫ (X' ◁ q) ≫ c' = (X' ◁ q) ≫ c' := corner_absorb_left hq hA'
  have hWe : (e ▷ Z) ≫ ((X ◁ q) ≫ c) = (X ◁ q) ≫ c := by rw [← whisker_exchange_assoc, hA]
  have hW'e : ((X' ◁ q) ≫ c') ≫ (Z ◁ e') = (X' ◁ q) ≫ c' := by rw [Category.assoc, hB']
  have L : ((e ⊗ₘ e') ⊗ₘ q) ≫ ((X ⊗ X') ◁ q) ≫ leftTensorPassageHom c c' =
      leftTensorPassageHom ((X ◁ q) ≫ c) ((X' ◁ q) ≫ c') := by
    rw [tensorHom_def (e ⊗ₘ e') q, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hq,
      ← whisker_exchange_assoc, leftTensorPassageHom_absorb hA hA', corner_leftTensor hq hC']
  have R : ((e ⊗ₘ e') ⊗ₘ q) ≫ (α_ X X' Z).hom ≫ (e ⊗ₘ ((X' ◁ q) ≫ c')) ≫ (e ⊗ₘ (q ⊗ₘ e')) ≫
        (α_ X Z X').inv ≫ (((X ◁ q) ≫ c) ⊗ₘ e') ≫ ((q ⊗ₘ e) ⊗ₘ e') ≫ (α_ Z X X').hom ≫
          (q ⊗ₘ (e ⊗ₘ e')) = leftTensorPassageHom ((X ◁ q) ≫ c) ((X' ◁ q) ≫ c') := by
    rw [tensorHom_comp_tensorHom_assoc e _ e, he, hW'r, tensorHom_comp_tensorHom_assoc _ e' _ e', hWr,
      he', ← associator_naturality, tensorHom_comp_tensorHom_assoc _ e' _ e', hWr, he',
      associator_naturality_assoc, tensorHom_comp_tensorHom_assoc e _ e, he, hW'l]
    unfold leftTensorPassageHom
    rw [tensorHom_def e, tensorHom_def _ e']
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hWe,
      ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hW'e]
  rw [L, R]

/-- The unit corner identity for an idempotent `q`. -/
theorem corner_unit (hq : q ≫ q = q) :
    (𝟙 (𝟙_ C) ⊗ₘ q) ≫ (𝟙_ C ◁ q) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv =
      (𝟙 (𝟙_ C) ⊗ₘ q) ≫ (λ_ Z).hom ≫ q ≫ (ρ_ Z).inv ≫ (q ⊗ₘ 𝟙 (𝟙_ C)) := by
  simp only [id_tensorHom, tensorHom_id, leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality,
    reassoc_of% hq]

end CornerTensor

end SymPlGH.Evaluation.Symmetric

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

variable {χ : K.ComponentDatum}

set_option maxHeartbeats 400000 in
/-- The tensor comparison of the inclusion of palettes is the identity of the projections. -/
theorem paletteInclusion_μ_f (A B : UnitPalette χ) :
    (Functor.LaxMonoidal.μ (paletteInclusion χ) A B).hom.f =
      (toExtComponent χ).map A.obj.p ⊗ₘ (toExtComponent χ).map B.obj.p := by
  change (Functor.LaxMonoidal.μ (paletteKaroubi χ) A B).f = _
  rw [Functor.LaxMonoidal.comp_μ, Karoubi.comp_f, IdempotentCompletion.liftFunctor_map_f]
  change (((toExtComponent χ).map A.obj.p ⊗ₘ (toExtComponent χ).map B.obj.p) ≫ 𝟙 _) ≫
    (toExtComponent χ).map (A.obj.p ⊗ₘ B.obj.p) = _
  have e := toExtComponent_tensorHom χ A.obj.p B.obj.p
  have h2 : ((toExtComponent χ).map A.obj.p ⊗ₘ (toExtComponent χ).map B.obj.p) ≫
      ((toExtComponent χ).map A.obj.p ⊗ₘ (toExtComponent χ).map B.obj.p) =
      (toExtComponent χ).map A.obj.p ⊗ₘ (toExtComponent χ).map B.obj.p := by
    rw [tensorHom_comp_tensorHom, ← Functor.map_comp, ← Functor.map_comp, A.obj.idem, B.obj.idem]
  rw [Category.comp_id]
  erw [e]
  exact h2

set_option maxHeartbeats 500000 in
/-- The unitor of the palette inclusion is the identity. -/
theorem paletteInclusion_ε_f : (Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f = 𝟙 _ := by
  change (Functor.LaxMonoidal.ε (paletteKaroubi χ)).f = _
  rw [Functor.LaxMonoidal.comp_ε, Karoubi.comp_f, IdempotentCompletion.liftFunctor_map_f]
  change (𝟙 _ ≫ 𝟙 _) ≫ (toExtComponent χ).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rfl

section Plus

variable (G : K.OpenedGrades χ)
  [LeftRigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  (T : G.paletteGrades.toStructuralGrading.Balanced)

/-- The tensor comparison of the central image of the even centre is the identity. -/
theorem centralImage_evenCenter_μ (A B : G.paletteGrades.Even T) :
    Functor.LaxMonoidal.μ (centralImage (G.paletteGrades.evenCenter T)) A B = 𝟙 _ := by
  simp [centralImage, GradeProjectors.evenCenter, Functor.LaxMonoidal.comp_μ]
  exact Category.comp_id _

/-- The unit comparison of the central image of the even centre is the identity. -/
theorem centralImage_evenCenter_ε :
    Functor.LaxMonoidal.ε (centralImage (G.paletteGrades.evenCenter T)) = 𝟙 _ := by
  simp [centralImage, GradeProjectors.evenCenter, Functor.LaxMonoidal.comp_ε]
  exact Category.comp_id _

/-- The inclusion of the plus part into the palette with the extras. -/
abbrev evenIncl : G.paletteGrades.Even T ⥤ UnitPalette₂ χ :=
  centralImage (G.paletteGrades.evenCenter T) ⋙ paletteInclusion χ

set_option maxHeartbeats 1000000 in
/-- The tensorator of the even inclusion is the tensor of the two projections. -/
theorem evenIncl_μ_f (A B : G.paletteGrades.Even T) :
    (Functor.LaxMonoidal.μ (evenIncl G T) A B).hom.f =
      (toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p := by
  rw [Functor.LaxMonoidal.comp_μ, centralImage_evenCenter_μ]
  change (Functor.LaxMonoidal.μ (paletteInclusion χ) A.obj B.obj).hom.f ≫
    (toExtComponent χ).map (A.obj.obj.p ⊗ₘ B.obj.obj.p) = _
  rw [paletteInclusion_μ_f]
  have e := toExtComponent_tensorHom χ A.obj.obj.p B.obj.obj.p
  have h2 : ((toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p) ≫
      ((toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p) =
      (toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p := by
    rw [tensorHom_comp_tensorHom, ← Functor.map_comp, ← Functor.map_comp, A.obj.obj.idem,
      B.obj.obj.idem]
  erw [e]
  exact h2

set_option maxHeartbeats 300000 in
/-- The unitor of the even inclusion is the identity. -/
theorem evenIncl_ε_f : (Functor.LaxMonoidal.ε (evenIncl G T)).hom.f = 𝟙 _ := by
  rw [Functor.LaxMonoidal.comp_ε, centralImage_evenCenter_ε]
  change (Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f ≫ (toExtComponent χ).map (𝟙 _) = _
  rw [paletteInclusion_ε_f, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The objects of the plus part have total grade one. -/
theorem even_grade (A : G.paletteGrades.Even T) :
    A.obj.obj.p ≫ (G.grades.projection 1).app A.obj.obj.X = A.obj.obj.p :=
  (G.grades.karoubi_homogeneous_iff _ _).mp ((G.grades.karoubi.full_homogeneous_iff _).mp A.property.1)

variable (hZ : ZeroGradePasses χ G)

/-- **The central functor of the plus part into the palette with the extras.** -/
def extrasJ : G.paletteGrades.Even T ⥤ Center (UnitPalette₂ χ) where
  obj A := extrasCentral G hZ A.obj (even_grade G T A)
  map {A B} f := extrasCentralMap G hZ (even_grade G T A) (even_grade G T B) f.hom
  map_id A := Center.ext _ _ ((paletteInclusion χ).map_id A.obj)
  map_comp f g := Center.ext _ _ ((paletteInclusion χ).map_comp f.hom g.hom)

/-- The unit comparison of the central functor. -/
def extrasJε : 𝟙_ (Center (UnitPalette₂ χ)) ⟶ (extrasJ G T hZ).obj (𝟙_ _) where
  f := Functor.LaxMonoidal.ε (evenIncl G T)
  comm U := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change ((Functor.LaxMonoidal.ε (evenIncl G T)).hom.f ⊗ₘ U.obj.p) ≫
        hbQ₂ (𝟙_ (UnitPalette χ)) U =
      (((𝟙 (𝟙_ (Component₂ χ)) ⊗ₘ U.obj.p) ≫ (λ_ U.obj.X).hom) ≫ (U.obj.p ≫ (ρ_ U.obj.X).inv)) ≫
        (U.obj.p ⊗ₘ (Functor.LaxMonoidal.ε (evenIncl G T)).hom.f)
    rw [evenIncl_ε_f]
    unfold hbQ₂
    have key := corner_unit (C := Component₂ χ) (Z := objQ₂ (ambU U)) (q := U.obj.p) U.obj.idem
    rw [← cQ₂_unit (ambU U)] at key
    simp only [Category.assoc]
    exact key

set_option maxHeartbeats 1000000 in
/-- The tensor comparison of the central functor. -/
def extrasJμ (A B : G.paletteGrades.Even T) :
    (extrasJ G T hZ).obj A ⊗ (extrasJ G T hZ).obj B ⟶ (extrasJ G T hZ).obj (A ⊗ B) where
  f := Functor.LaxMonoidal.μ (evenIncl G T) A B
  comm U := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change ((Functor.LaxMonoidal.μ (evenIncl G T) A B).hom.f ⊗ₘ U.obj.p) ≫ hbQ₂ (A ⊗ B).obj U =
      (((((toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p) ⊗ₘ U.obj.p) ≫ (α_ _ _ _).hom) ≫
          (((toExtComponent χ).map A.obj.obj.p ⊗ₘ hbQ₂ B.obj U) ≫
          ((((toExtComponent χ).map A.obj.obj.p ⊗ₘ (U.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p)) ≫ (α_ _ _ _).inv) ≫
          ((hbQ₂ A.obj U ⊗ₘ (toExtComponent χ).map B.obj.obj.p) ≫
          (((U.obj.p ⊗ₘ (toExtComponent χ).map A.obj.obj.p) ⊗ₘ (toExtComponent χ).map B.obj.obj.p) ≫ (α_ _ _ _).hom)))))
          ≫
        (U.obj.p ⊗ₘ (Functor.LaxMonoidal.μ (evenIncl G T) A B).hom.f)
    rw [evenIncl_μ_f]
    unfold hbQ₂
    have ct := cQ₂_tensor_left A.obj.obj.p B.obj.obj.p G hZ (even_grade G T A) A.obj.obj.idem A.obj.property
      (even_grade G T B) B.obj.obj.idem B.obj.property (ambU U)
    have key := corner_leftTensor_full (toExt_idem _ A.obj.obj.idem) (toExt_idem _ B.obj.obj.idem)
      U.obj.idem (cQ₂_absorb_left _ A.obj.obj.idem (ambU U)) (cQ₂_absorb_right _ A.obj.obj.idem (ambU U))
      (hbQ₂_pass G hZ A.obj (even_grade G T A) U) (cQ₂_absorb_left _ B.obj.obj.idem (ambU U))
      (cQ₂_absorb_right _ B.obj.obj.idem (ambU U)) (hbQ₂_pass G hZ B.obj (even_grade G T B) U)
    have ct' : cQ₂ (A ⊗ B).obj.obj.p (ambU U) =
        leftTensorPassageHom (cQ₂ A.obj.obj.p (ambU U)) (cQ₂ B.obj.obj.p (ambU U)) := ct.symm
    rw [ct']
    simp only [Category.assoc]
    exact key

set_option maxHeartbeats 500000 in
/-- `(extrasJε G T hZ).f` is an isomorphism. -/
instance extrasJε_isIso : IsIso (extrasJε G T hZ).f :=
  inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (evenIncl G T)))

set_option maxHeartbeats 1700000 in
/-- `(extrasJμ G T hZ A B).f` is an isomorphism. -/
instance extrasJμ_isIso (A B : G.paletteGrades.Even T) : IsIso (extrasJμ G T hZ A B).f :=
  inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (evenIncl G T) A B))

/-- The unit comparison of the central functor, as an isomorphism. -/
def extrasJεIso : 𝟙_ (Center (UnitPalette₂ χ)) ≅ (extrasJ G T hZ).obj (𝟙_ _) := Center.isoMk (extrasJε G T hZ)

/-- The tensor comparison of the central functor, as an isomorphism. -/
def extrasJμIso (A B : G.paletteGrades.Even T) : (extrasJ G T hZ).obj A ⊗ (extrasJ G T hZ).obj B ≅
    (extrasJ G T hZ).obj (A ⊗ B) :=
  Center.isoMk (extrasJμ G T hZ A B)

/-- The central image of the even centre sends an arrow to its underlying arrow. -/
theorem centralImage_evenCenter_map {A B : G.paletteGrades.Even T} (f : A ⟶ B) :
    (centralImage (G.paletteGrades.evenCenter T)).map f = f.hom := rfl

attribute [local irreducible] paletteInclusion in
/-- The even inclusion on an arrow is the palette inclusion of that arrow. -/
theorem evenIncl_map {A B : G.paletteGrades.Even T} (f : A ⟶ B) :
    (evenIncl G T).map f = (paletteInclusion χ).map f.hom :=
  congrArg (paletteInclusion χ).map (centralImage_evenCenter_map G T f)

attribute [local irreducible] paletteInclusion in
/-- The underlying arrow of the central functor of the plus part on an arrow is its even inclusion. -/
theorem extrasJ_map_f {A B : G.paletteGrades.Even T} (f : A ⟶ B) :
    ((extrasJ G T hZ).map f).f = (evenIncl G T).map f :=
  (extrasCentralMap_f G hZ (even_grade G T A) (even_grade G T B) f.hom).trans (evenIncl_map G T f).symm

attribute [local irreducible] paletteInclusion in
set_option maxHeartbeats 300000 in
/-- The tensor comparison of the central functor of the plus part is natural in the left factor. -/
theorem extrasJ_μ_natural_left {A B : G.paletteGrades.Even T} (f : A ⟶ B) (C : G.paletteGrades.Even T) :
    (extrasJ G T hZ).map f ▷ (extrasJ G T hZ).obj C ≫ (extrasJμIso G T hZ B C).hom =
      (extrasJμIso G T hZ A C).hom ≫ (extrasJ G T hZ).map (f ▷ C) := Center.ext _ _ (by
  rw [Center.comp_f, Center.comp_f, Center.whiskerRight_f, extrasJ_map_f, extrasJ_map_f]
  exact Functor.LaxMonoidal.μ_natural_left (evenIncl G T) f C)

attribute [local irreducible] paletteInclusion in
set_option maxHeartbeats 300000 in
/-- The tensor comparison of the central functor of the plus part is natural in the right factor. -/
theorem extrasJ_μ_natural_right {A B : G.paletteGrades.Even T} (C : G.paletteGrades.Even T) (f : A ⟶ B) :
    (extrasJ G T hZ).obj C ◁ (extrasJ G T hZ).map f ≫ (extrasJμIso G T hZ C B).hom =
      (extrasJμIso G T hZ C A).hom ≫ (extrasJ G T hZ).map (C ◁ f) := Center.ext _ _ (by
  rw [Center.comp_f, Center.comp_f, Center.whiskerLeft_f, extrasJ_map_f, extrasJ_map_f]
  exact Functor.LaxMonoidal.μ_natural_right (evenIncl G T) C f)

attribute [local irreducible] paletteInclusion in
set_option maxHeartbeats 300000 in
/-- The tensor comparison of the central functor of the plus part is compatible with the
    associators. -/
theorem extrasJ_associativity (A B C : G.paletteGrades.Even T) :
    (extrasJμIso G T hZ A B).hom ▷ (extrasJ G T hZ).obj C ≫ (extrasJμIso G T hZ (A ⊗ B) C).hom ≫
        (extrasJ G T hZ).map (α_ A B C).hom =
      (α_ ((extrasJ G T hZ).obj A) ((extrasJ G T hZ).obj B) ((extrasJ G T hZ).obj C)).hom ≫
          (extrasJ G T hZ).obj A ◁ (extrasJμIso G T hZ B C).hom ≫
        (extrasJμIso G T hZ A (B ⊗ C)).hom := Center.ext _ _ (by
  rw [Center.comp_f, Center.comp_f, Center.comp_f, Center.comp_f, Center.whiskerRight_f,
    Center.whiskerLeft_f, Center.associator_hom_f, extrasJ_map_f]
  exact Functor.LaxMonoidal.associativity (evenIncl G T) A B C)

attribute [local irreducible] paletteInclusion in
/-- The comparisons of the central functor of the plus part are compatible with the left unitors. -/
theorem extrasJ_left_unitality (A : G.paletteGrades.Even T) :
    (λ_ ((extrasJ G T hZ).obj A)).hom = (extrasJεIso G T hZ).hom ▷ (extrasJ G T hZ).obj A ≫
        (extrasJμIso G T hZ (𝟙_ _) A).hom ≫
      (extrasJ G T hZ).map (λ_ A).hom := Center.ext _ _ (by
  rw [Center.comp_f, Center.comp_f, Center.whiskerRight_f, Center.leftUnitor_hom_f, extrasJ_map_f]
  exact Functor.LaxMonoidal.left_unitality (evenIncl G T) A)

attribute [local irreducible] paletteInclusion in
/-- The comparisons of the central functor of the plus part are compatible with the right unitors. -/
theorem extrasJ_right_unitality (A : G.paletteGrades.Even T) :
    (ρ_ ((extrasJ G T hZ).obj A)).hom = (extrasJ G T hZ).obj A ◁ (extrasJεIso G T hZ).hom ≫
        (extrasJμIso G T hZ A (𝟙_ _)).hom ≫
      (extrasJ G T hZ).map (ρ_ A).hom := Center.ext _ _ (by
  rw [Center.comp_f, Center.comp_f, Center.whiskerLeft_f, Center.rightUnitor_hom_f, extrasJ_map_f]
  exact Functor.LaxMonoidal.right_unitality (evenIncl G T) A)

attribute [local irreducible] paletteInclusion in
/-- The monoidal structure of the central functor: its comparisons are those of the inclusion of
the plus part. -/
def extrasJCore : (extrasJ G T hZ).CoreMonoidal where
  εIso := extrasJεIso G T hZ
  μIso := extrasJμIso G T hZ
  μIso_hom_natural_left f X' := extrasJ_μ_natural_left G T hZ f X'
  μIso_hom_natural_right X' f := extrasJ_μ_natural_right G T hZ X' f
  associativity := extrasJ_associativity G T hZ
  left_unitality := extrasJ_left_unitality G T hZ
  right_unitality := extrasJ_right_unitality G T hZ

section Braiding

variable {X Y : K.Component χ} {p : X ⟶ X} {q : Y ⟶ Y}

omit [LeftRigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)] in
/-- The braiding restricted to corners of idempotents. -/
theorem braid_corner_D (hp : p ≫ p = p) (hq : q ≫ q = q) :
    (p ⊗ₘ q) ≫ ((p ⊗ₘ q) ≫ (β_ X Y).hom) = ((X ◁ q) ≫ (p ▷ Y) ≫ (β_ X Y).hom) ≫ (q ⊗ₘ p) := by
  have i : (p ⊗ₘ q) ≫ (p ⊗ₘ q) = p ⊗ₘ q := by rw [tensorHom_comp_tensorHom, hp, hq]
  rw [← Category.assoc (X ◁ q), ← tensorHom_def', Category.assoc,
    ← BraidedCategory.braiding_naturality]

omit [LeftRigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)] in
/-- The braiding between two idempotent corners commutes with the corner idempotents on both sides. -/
theorem braid_corner_D' (hp : p ≫ p = p) (hq : q ≫ q = q) :
    ((X ◁ q) ≫ (p ▷ Y) ≫ (β_ X Y).hom) ≫ ((q ⊗ₘ p) ≫ (q ⊗ₘ p)) =
      (p ⊗ₘ q) ≫ ((p ⊗ₘ q) ≫ ((p ⊗ₘ q) ≫ (β_ X Y).hom)) := by
  have i : (p ⊗ₘ q) ≫ (p ⊗ₘ q) = p ⊗ₘ q := by rw [tensorHom_comp_tensorHom, hp, hq]
  have i' : (q ⊗ₘ p) ≫ (q ⊗ₘ p) = q ⊗ₘ p := by rw [tensorHom_comp_tensorHom, hq, hp]
  rw [i', ← braid_corner_D hp hq, reassoc_of% i, reassoc_of% i]

end Braiding

set_option maxHeartbeats 1700000 in
/-- The central functor is braided: on the inclusion of an even object the half-braiding is the
braiding of the palette. -/
@[instance_reducible]
def extrasJBraided : (extrasJ G T hZ).Braided :=
  { (extrasJCore G T hZ).toMonoidal with
    braided := fun A B => Center.ext _ _ (by
      apply ObjectProperty.hom_ext
      apply Karoubi.hom_ext
      change (Functor.LaxMonoidal.μ (evenIncl G T) A B).hom.f ≫
          (toExtComponent χ).map ((A.obj.obj.p ⊗ₘ B.obj.obj.p) ≫ (β_ A.obj.obj.X B.obj.obj.X).hom) =
        hbQ₂ A.obj ((paletteInclusion χ).obj B.obj) ≫ (Functor.LaxMonoidal.μ (evenIncl G T) B A).hom.f
      rw [evenIncl_μ_f, evenIncl_μ_f]
      unfold hbQ₂
      have hr : cQ₂ A.obj.obj.p (ambU ((paletteInclusion χ).obj B.obj)) =
          passQ₂ A.obj.obj.p B.obj.obj.X := cQ₂_reading _ _
      rw [hr, passQ₂_def]
      have hE := congrArg (toExtComponent χ).map (braid_corner_D A.obj.obj.idem B.obj.obj.idem)
      rw [Functor.map_comp (toExtComponent χ) (A.obj.obj.p ⊗ₘ B.obj.obj.p),
        Functor.map_comp (toExtComponent χ) (_ ≫ _ ≫ _) (B.obj.obj.p ⊗ₘ A.obj.obj.p),
        Functor.map_comp (toExtComponent χ) (A.obj.obj.X ◁ B.obj.obj.p),
        Functor.map_comp (toExtComponent χ) (A.obj.obj.p ▷ B.obj.obj.X),
        toExtComponent_tensorHom, toExtComponent_tensorHom, toExtComponent_whiskerLeft,
        toExtComponent_whiskerRight] at hE
      exact hE) }

attribute [local irreducible] paletteInclusion in
/-- The identification of the central image with the inclusion of the plus part. -/
def extrasτ : centralImage (extrasJ G T hZ) ≅ evenIncl G T :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
    (Category.comp_id _).trans ((Category.id_comp ((evenIncl G T).map f)).symm))

attribute [local instance] extrasJBraided

set_option maxHeartbeats 1500000 in
/-- **The central functor intertwines the sector passages**: on the inclusion of a palette object
its half-braiding is the inclusion of the braiding of the palette. -/
theorem extras_passage :
    PreservesSectorPassage (K := paletteInclusion χ) (J := G.paletteGrades.evenCenter T)
      (J' := extrasJ G T hZ) (extrasτ G T hZ) := by
  intro A Z
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change hbQ₂ A.obj ((paletteInclusion χ).obj Z) ≫
      (((toExtComponent χ).map Z.obj.p ⊗ₘ (toExtComponent χ).map A.obj.obj.p) ≫
        (Functor.LaxMonoidal.μ (paletteInclusion χ) Z A.obj).hom.f) =
    (((toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map Z.obj.p) ≫
      ((Functor.LaxMonoidal.μ (paletteInclusion χ) A.obj Z).hom.f ≫
        (toExtComponent χ).map ((A.obj.obj.p ⊗ₘ Z.obj.p) ≫ (β_ A.obj.obj.X Z.obj.X).hom)))
  rw [paletteInclusion_μ_f, paletteInclusion_μ_f]
  unfold hbQ₂
  have hr : cQ₂ A.obj.obj.p (ambU ((paletteInclusion χ).obj Z)) = passQ₂ A.obj.obj.p Z.obj.X :=
    cQ₂_reading _ _
  rw [hr, passQ₂_def]
  have hE := congrArg (toExtComponent χ).map (braid_corner_D' A.obj.obj.idem Z.obj.idem)
  rw [Functor.map_comp (toExtComponent χ) (_ ≫ _ ≫ _) ((Z.obj.p ⊗ₘ A.obj.obj.p) ≫ (Z.obj.p ⊗ₘ A.obj.obj.p)),
    Functor.map_comp (toExtComponent χ) (A.obj.obj.X ◁ Z.obj.p),
    Functor.map_comp (toExtComponent χ) (A.obj.obj.p ▷ Z.obj.X),
    Functor.map_comp (toExtComponent χ) (Z.obj.p ⊗ₘ A.obj.obj.p),
    Functor.map_comp (toExtComponent χ) (A.obj.obj.p ⊗ₘ Z.obj.p),
    Functor.map_comp (toExtComponent χ) (A.obj.obj.p ⊗ₘ Z.obj.p),
    toExtComponent_tensorHom, toExtComponent_tensorHom, toExtComponent_whiskerLeft,
    toExtComponent_whiskerRight] at hE
  exact hE

attribute [local irreducible] paletteInclusion in
set_option maxHeartbeats 300000 in
/-- The extras transformation is monoidal. -/
theorem extrasτ_monoidal : NatTrans.IsMonoidal (extrasτ G T hZ).hom where
  unit := by
    change (𝟙 _ ≫ (extrasJε G T hZ).f) ≫ 𝟙 _ = Functor.LaxMonoidal.ε (evenIncl G T)
    erw [Category.id_comp, Category.comp_id]
    rfl
  tensor A B := by
    change (𝟙 _ ≫ (extrasJμ G T hZ A B).f) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ (evenIncl G T) A B
    erw [Category.id_comp, Category.comp_id]

attribute [local irreducible] paletteInclusion in
/-- The central image of the extras functor is additive. -/
theorem extrasJ_additive : (centralImage (extrasJ G T hZ)).Additive where
  map_add {_ _ f g} := by
    change (paletteInclusion χ).map (f + g).hom =
      (paletteInclusion χ).map f.hom + (paletteInclusion χ).map g.hom
    exact Functor.map_add _

attribute [local irreducible] paletteInclusion in
/-- The central image of the extras functor is linear. -/
theorem extrasJ_linear : (centralImage (extrasJ G T hZ)).Linear ℂ where
  map_smul {_ _} f c := by
    change (paletteInclusion χ).map (c • f).hom = c • (paletteInclusion χ).map f.hom
    exact Functor.map_smul _ _ _

end Plus

variable (G : K.OpenedGrades χ)

variable (rows : ∀ X : K.Component χ, (K.componentDagger χ).toComplexDagger.RowState X)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y))

/-- **The central functor of the plus part into the palette with the extras** (Lemma 17.16): a braided central functor
`J` of the plus part into the palette with the extras whose central image is the inclusion of the plus part (`τ`),
intertwining the sector passages, unitary, with monoidal identification `τ`. -/
structure ExtrasCenter (ι : PaletteInclusionLaws χ)
    (T : letI := paletteLeftRigid rows fin
      haveI := palette_isIdempotentComplete rows fin
      G.paletteGrades.toStructuralGrading.Balanced) where
  J : (letI := paletteLeftRigid rows fin
      haveI := palette_isIdempotentComplete rows fin
      G.paletteGrades.Even T) ⥤ Center (UnitPalette₂ χ)
  [braided : J.Braided]
  [additive : (centralImage J).Additive]
  [linear : (centralImage J).Linear ℂ]
  τ : centralImage J ≅
    (letI := paletteLeftRigid rows fin
     haveI := palette_isIdempotentComplete rows fin
     centralImage (G.paletteGrades.evenCenter T)) ⋙ paletteInclusion χ
  passage : letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    letI := ι.monoidal
    letI := ι.additive
    letI := ι.linear
    PreservesSectorPassage (K := paletteInclusion χ) (J := G.paletteGrades.evenCenter T) (J' := J) τ
  unitary : ∀ A Z, (paletteDagger₂ χ).adjoint (centralPassage J A Z).hom = (centralPassage J A Z).inv
  τ_monoidal : letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    letI := ι.monoidal
    NatTrans.IsMonoidal τ.hom

attribute [instance] ExtrasCenter.braided ExtrasCenter.additive ExtrasCenter.linear

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
