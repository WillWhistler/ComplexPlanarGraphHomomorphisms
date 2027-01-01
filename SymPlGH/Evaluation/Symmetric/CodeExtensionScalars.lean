module

public import SymPlGH.Evaluation.Symmetric.CodeExtension
public import SymPlGH.Evaluation.Symmetric.GradeAssembly

/-!
# Scalars of the first opening pass every object of the extended opening

See Section 17. A sector map `t : J(A) ⟶ 𝟙` of the
ranges of `F₁` commutes with the half-braidings of the extended central functor: on an included range
the half-braiding is the braiding of the ranges (the passage of the extension), natural in its first
argument; every range with the extras is a retract of an included word, and the half-braiding is
natural for the extras. Hence every scalar of the first opening, read in the extended opening, passes
every object there (`scalar₂_passes`, stated in coend terms with `scalar₂ = mapHom ι τ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

section Generic

variable {S : Type*} [Category S] [MonoidalCategory S] {C : Type*} [Category C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]

/-- A unit scalar whiskered on the right. -/
theorem unitScalar_rightWhisker {I : S ⥤ C} [I.Monoidal] {A : S} (c : I.obj A ⊗ 𝟙_ C ⟶ 𝟙_ C)
    (x : F.obj A) (Y : C) :
    comp (comp (source (I := I) (F := F) (λ_ Y).inv) (rightWhisker Y (of A c x)))
        (source (λ_ Y).hom) =
      of A (I.obj A ◁ (λ_ Y).inv ≫ (α_ _ _ _).inv ≫ c ▷ Y ≫ (λ_ Y).hom) x := by
  rw [rightWhisker_of, comp_source_of, comp_of_source]
  simp only [Category.assoc]

/-- A unit scalar whiskered on the left. -/
theorem unitScalar_leftWhisker [BraidedCategory S] (J : S ⥤ Center C) [J.Braided] {A : S}
    (c : (centralImage J).obj A ⊗ 𝟙_ C ⟶ 𝟙_ C) (x : F.obj A) (Y : C) :
    comp (comp (source (I := centralImage J) (F := F) (ρ_ Y).inv) (leftWhisker J Y (of A c x)))
        (source (ρ_ Y).hom) =
      of A ((centralImage J).obj A ◁ (ρ_ Y).inv ≫ leftCoefficient J Y c ≫ (ρ_ Y).hom) x := by
  rw [leftWhisker_of, comp_source_of, comp_of_source]
  simp only [Category.assoc]

end Generic

namespace Extension

variable (X : K.Extension)

/-- An included word as a range with the extras. -/
abbrev incWord (W : Word Unit) : X.Ambient := (rangeInclusion X.E X.t Φ).obj (strictWord Φ W)

/-- The lift of the word projection is the identity. -/
theorem liftHom_wordP (W : Word Unit) :
    liftHom X.E X.t (wordP (F₁ := F₁) W) = 𝟙 (liftObj X.E X.t ⟨W⟩) := by
  apply Obj.read_injective
  rw [read_liftHom, wordP_eq]
  rfl

/-- A range with the extras into the included word of its idempotent. -/
def toIncWord (Y : X.Ambient) : Y ⟶ X.incWord Y.obj.X.word :=
  ObjectProperty.homMk ⟨Y.obj.p, by
    change Y.obj.p ≫ Y.obj.p ≫ liftHom X.E X.t (wordP (F₁ := F₁) Y.obj.X.word) = Y.obj.p
    rw [X.liftHom_wordP, Category.comp_id, Y.obj.idem]⟩

/-- The included word of the idempotent onto the range. -/
def fromIncWord (Y : X.Ambient) : X.incWord Y.obj.X.word ⟶ Y :=
  ObjectProperty.homMk ⟨Y.obj.p, by
    change liftHom X.E X.t (wordP (F₁ := F₁) Y.obj.X.word) ≫ Y.obj.p ≫ Y.obj.p = Y.obj.p
    rw [X.liftHom_wordP, Category.id_comp, Y.obj.idem]⟩

/-- The map to the included word followed by the map back is the identity. -/
@[reassoc]
theorem toIncWord_fromIncWord (Y : X.Ambient) : X.toIncWord Y ≫ X.fromIncWord Y = 𝟙 Y :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ Y.obj.idem)

/-- The range inclusion preserves left whiskering. -/
theorem inclusion_whiskerLeft (Z : Φ.Ranges) {Y Y' : Φ.Ranges} (f : Y ⟶ Y') :
    (rangeInclusion X.E X.t Φ).obj Z ◁ (rangeInclusion X.E X.t Φ).map f =
      (rangeInclusion X.E X.t Φ).map (Z ◁ f) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion preserves right whiskering. -/
theorem inclusion_whiskerRight {Y Y' : Φ.Ranges} (f : Y ⟶ Y') (Z : Φ.Ranges) :
    (rangeInclusion X.E X.t Φ).map f ▷ (rangeInclusion X.E X.t Φ).obj Z =
      (rangeInclusion X.E X.t Φ).map (f ▷ Z) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion preserves the right unitor. -/
theorem inclusion_rightUnitor (Z : Φ.Ranges) :
    (ρ_ ((rangeInclusion X.E X.t Φ).obj Z)).hom = (rangeInclusion X.E X.t Φ).map (ρ_ Z).hom :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion preserves the left unitor. -/
theorem inclusion_leftUnitor (Z : Φ.Ranges) :
    (λ_ ((rangeInclusion X.E X.t Φ).obj Z)).hom = (rangeInclusion X.E X.t Φ).map (λ_ Z).hom :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- A sector map to the unit of the ranges of `F₁`, read with the extras. -/
abbrev readSector {A : K.S} (t : (centralImage K.J).obj A ⟶ 𝟙_ Φ.Ranges) :
    (centralImage X.J').obj A ⟶ 𝟙_ X.Ambient :=
  X.τ.hom.app A ≫ (rangeInclusion X.E X.t Φ).map t

/-- On an included range, a sector map commutes with the half-braiding. -/
theorem readSector_passes_inc {A : K.S} (t : (centralImage K.J).obj A ⟶ 𝟙_ Φ.Ranges)
    (Z : Φ.Ranges) :
    (centralPassage X.J' A ((rangeInclusion X.E X.t Φ).obj Z)).hom ≫
        ((rangeInclusion X.E X.t Φ).obj Z ◁ X.readSector t) ≫ (ρ_ _).hom =
      (X.readSector t ▷ (rangeInclusion X.E X.t Φ).obj Z) ≫ (λ_ _).hom := by
  have hpass : (centralPassage X.J' A ((rangeInclusion X.E X.t Φ).obj Z)).hom ≫
      ((rangeInclusion X.E X.t Φ).obj Z ◁ X.τ.hom.app A) =
      (X.τ.hom.app A ▷ (rangeInclusion X.E X.t Φ).obj Z) ≫
        (rangeInclusion X.E X.t Φ).map (centralPassage K.J A Z).hom := by
    have h := X.passage A Z
    erw [Category.comp_id, Category.id_comp] at h
    exact h
  have hbr : (centralPassage K.J A Z).hom ≫ (Z ◁ t) ≫ (ρ_ Z).hom = (t ▷ Z) ≫ (λ_ Z).hom := by
    rw [K.passage_forward, ← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]
  have key := congrArg (rangeInclusion X.E X.t Φ).map hbr
  simp only [Functor.map_comp] at key
  rw [← X.inclusion_whiskerLeft, ← X.inclusion_rightUnitor, ← X.inclusion_whiskerRight,
    ← X.inclusion_leftUnitor] at key
  let ι := rangeInclusion X.E X.t Φ
  have e1 := MonoidalCategory.whiskerLeft_comp (ι.obj Z) (X.τ.hom.app A) (ι.map t)
  have e2 := comp_whiskerRight (X.τ.hom.app A) (ι.map t) (ι.obj Z)
  exact (congrArg (fun k => (centralPassage X.J' A (ι.obj Z)).hom ≫ k ≫ (ρ_ (ι.obj Z)).hom) e1).trans
    ((congrArg (fun k => (centralPassage X.J' A (ι.obj Z)).hom ≫ k) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (ι.obj Z ◁ ι.map t ≫ (ρ_ (ι.obj Z)).hom)) hpass).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (fun k => X.τ.hom.app A ▷ ι.obj Z ≫ k) key).trans
    ((Category.assoc _ _ _).symm.trans
    (congrArg (fun k => k ≫ (λ_ (ι.obj Z)).hom) e2.symm)))))))

/-- A sector map commutes with the half-braiding past every range with the extras. -/
theorem readSector_passes {A : K.S} (t : (centralImage K.J).obj A ⟶ 𝟙_ Φ.Ranges) (Y : X.Ambient) :
    (centralPassage X.J' A Y).hom ≫ (Y ◁ X.readSector t) ≫ (ρ_ Y).hom =
      (X.readSector t ▷ Y) ≫ (λ_ Y).hom := by
  have nat : (centralImage X.J').obj A ◁ X.fromIncWord Y ≫ (centralPassage X.J' A Y).hom =
      (centralPassage X.J' A (X.incWord Y.obj.X.word)).hom ≫
        (X.fromIncWord Y ▷ (centralImage X.J').obj A) :=
    (X.J'.obj A).2.naturality _
  calc (centralPassage X.J' A Y).hom ≫ (Y ◁ X.readSector t) ≫ (ρ_ Y).hom
      = (centralImage X.J').obj A ◁ X.toIncWord Y ≫
          ((centralImage X.J').obj A ◁ X.fromIncWord Y ≫ (centralPassage X.J' A Y).hom) ≫
            (Y ◁ X.readSector t) ≫ (ρ_ Y).hom := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, X.toIncWord_fromIncWord,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (centralImage X.J').obj A ◁ X.toIncWord Y ≫
          ((centralPassage X.J' A (X.incWord Y.obj.X.word)).hom ≫
            (X.incWord Y.obj.X.word ◁ X.readSector t) ≫ (ρ_ _).hom) ≫ X.fromIncWord Y := by
        rw [nat]
        simp only [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    _ = (centralImage X.J').obj A ◁ X.toIncWord Y ≫
          ((X.readSector t ▷ X.incWord Y.obj.X.word) ≫ (λ_ _).hom) ≫ X.fromIncWord Y := by
        rw [X.readSector_passes_inc t (strictWord Φ Y.obj.X.word)]
    _ = (X.readSector t ▷ Y) ≫ (λ_ Y).hom := by
        simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
          X.toIncWord_fromIncWord, Category.comp_id]

/-- The coefficient identity behind the passing of a scalar. -/
theorem coefficient_passes {A : K.S} (t : (centralImage K.J).obj A ⟶ 𝟙_ Φ.Ranges) (Y : X.Ambient) :
    (centralImage X.J').obj A ◁ (λ_ Y).inv ≫ (α_ _ _ _).inv ≫
        ((ρ_ _).hom ≫ X.readSector t) ▷ Y ≫ (λ_ Y).hom =
      (centralImage X.J').obj A ◁ (ρ_ Y).inv ≫
        leftCoefficient X.J' Y ((ρ_ _).hom ≫ X.readSector t) ≫ (ρ_ Y).hom := by
  have L : (centralImage X.J').obj A ◁ (λ_ Y).inv ≫ (α_ _ _ _).inv ≫
      ((ρ_ _).hom ≫ X.readSector t) ▷ Y ≫ (λ_ Y).hom = X.readSector t ▷ Y ≫ (λ_ Y).hom := by
    monoidal
  have R : (centralImage X.J').obj A ◁ (ρ_ Y).inv ≫
        leftCoefficient X.J' Y ((ρ_ _).hom ≫ X.readSector t) ≫ (ρ_ Y).hom =
      (centralPassage X.J' A Y).hom ≫ (Y ◁ X.readSector t) ≫ (ρ_ Y).hom := by
    simp only [leftCoefficient, leftRoute]
    monoidal
  rw [L, R, X.readSector_passes t Y]

/-- The map coefficient at the unit is the sector reading of `s₁`, between right unitors. -/
theorem mapCoefficient_unit {A : K.S} (s₁ : (centralImage K.J).obj A ⊗ 𝟙_ Φ.Ranges ⟶ 𝟙_ Φ.Ranges) :
    mapCoefficient (rangeInclusion X.E X.t Φ) X.τ s₁ =
      (ρ_ _).hom ≫ X.readSector ((ρ_ _).inv ≫ s₁) := by
  let ι := rangeInclusion X.E X.t Φ
  have hρ : (ρ_ (ι.obj ((centralImage K.J).obj A))).hom ≫ ι.map (ρ_ ((centralImage K.J).obj A)).inv =
      𝟙 _ := by
    erw [X.inclusion_rightUnitor, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl
  have hnat := rightUnitor_naturality (X.τ.hom.app A)
  change (X.τ.hom.app A ▷ ι.obj (𝟙_ Φ.Ranges)) ≫ 𝟙 _ ≫ ι.map s₁ =
    (ρ_ _).hom ≫ X.τ.hom.app A ≫ ι.map ((ρ_ _).inv ≫ s₁)
  erw [Category.id_comp, Functor.map_comp, ← reassoc_of% hnat]
  exact congrArg (fun k => X.τ.hom.app A ▷ ι.obj (𝟙_ Φ.Ranges) ≫ k)
    ((Category.id_comp (ι.map s₁)).symm.trans
      ((congrArg (fun k => k ≫ ι.map s₁) hρ.symm).trans (Category.assoc _ _ _)))

/-- A scalar of the first opening read in the extended opening. -/
def scalar₂ (u : Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (𝟙_ Φ.Ranges)) :
    Hom (centralImage X.J') K.fib (𝟙_ X.Ambient) (𝟙_ X.Ambient) :=
  mapHom (I := centralImage K.J) (I' := centralImage X.J') (F := K.fib) (X := 𝟙_ Φ.Ranges)
    (Y := 𝟙_ Φ.Ranges) (rangeInclusion X.E X.t Φ) X.τ u

/-- The coefficient of a pure scalar read with the extras, through the unitors. -/
abbrev coeffAmb {A : K.S} (s : (centralImage K.J).obj A ⊗ 𝟙_ Φ.Ranges ⟶ 𝟙_ Φ.Ranges) :
    (centralImage X.J').obj A ⊗ 𝟙_ X.Ambient ⟶ 𝟙_ X.Ambient :=
  (ρ_ _).hom ≫ X.readSector ((ρ_ _).inv ≫ s)

/-- The second-opening scalar of the coefficient `of A s x` is the coefficient `of A (X.coeffAmb s)
    x`. -/
theorem scalar₂_of {A : K.S} (s : (centralImage K.J).obj A ⊗ 𝟙_ Φ.Ranges ⟶ 𝟙_ Φ.Ranges)
    (x : K.fib.obj A) :
    X.scalar₂ (of A s x) = of (I := centralImage X.J') (F := K.fib) A (X.coeffAmb s) x :=
  (mapHom_of (I := centralImage K.J) (I' := centralImage X.J') (F := K.fib) (X := 𝟙_ Φ.Ranges)
    (Y := 𝟙_ Φ.Ranges) _ _ s x).trans
    (congrArg (fun c => of (I := centralImage X.J') (F := K.fib) A c x) (X.mapCoefficient_unit s))

set_option maxHeartbeats 1000000 in
/-- The second-opening scalar of a coefficient passes every object. -/
theorem scalar₂_passes_of {A : K.S} (s : (centralImage K.J).obj A ⊗ 𝟙_ Φ.Ranges ⟶ 𝟙_ Φ.Ranges)
    (x : K.fib.obj A) (Y : X.Ambient) :
    comp (comp (source (I := centralImage X.J') (F := K.fib) (λ_ Y).inv)
        (rightWhisker (I := centralImage X.J') (F := K.fib) Y (X.scalar₂ (of A s x))))
        (source (I := centralImage X.J') (F := K.fib) (λ_ Y).hom) =
      comp (comp (source (I := centralImage X.J') (F := K.fib) (ρ_ Y).inv)
        (leftWhisker X.J' (F := K.fib) Y (X.scalar₂ (of A s x))))
        (source (I := centralImage X.J') (F := K.fib) (ρ_ Y).hom) := by
  rw [X.scalar₂_of]
  exact (unitScalar_rightWhisker (I := centralImage X.J') (F := K.fib) (X.coeffAmb s) x Y).trans
    ((congrArg (fun c => of (I := centralImage X.J') (F := K.fib) A c x)
      (X.coefficient_passes ((ρ_ _).inv ≫ s) Y)).trans
    (unitScalar_leftWhisker X.J' (F := K.fib) (X.coeffAmb s) x Y).symm)

/-- The second-opening scalar map is additive. -/
theorem scalar₂_add (f g : Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (𝟙_ Φ.Ranges)) :
    X.scalar₂ (f + g) = X.scalar₂ f + X.scalar₂ g := map_add _ f g

/-- The second-opening scalar map preserves zero. -/
theorem scalar₂_zero : X.scalar₂ 0 = 0 := map_zero _

/-- **Every scalar of the first opening passes every object of the extended opening**: whiskering
it on the left or on the right of any object gives the same arrow up to the unitors. -/
theorem scalar₂_passes (u : Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (𝟙_ Φ.Ranges))
    (Y : X.Ambient) :
    comp (comp (source (I := centralImage X.J') (F := K.fib) (λ_ Y).inv)
        (rightWhisker (I := centralImage X.J') (F := K.fib) Y (X.scalar₂ u)))
        (source (I := centralImage X.J') (F := K.fib) (λ_ Y).hom) =
      comp (comp (source (I := centralImage X.J') (F := K.fib) (ρ_ Y).inv)
        (leftWhisker X.J' (F := K.fib) Y (X.scalar₂ u)))
        (source (I := centralImage X.J') (F := K.fib) (ρ_ Y).hom) := by
  refine CompactOpening.hom_induction (P := fun u =>
      comp (comp (source (I := centralImage X.J') (F := K.fib) (λ_ Y).inv)
        (rightWhisker (I := centralImage X.J') (F := K.fib) Y (X.scalar₂ u)))
        (source (I := centralImage X.J') (F := K.fib) (λ_ Y).hom) =
      comp (comp (source (I := centralImage X.J') (F := K.fib) (ρ_ Y).inv)
        (leftWhisker X.J' (F := K.fib) Y (X.scalar₂ u)))
        (source (I := centralImage X.J') (F := K.fib) (ρ_ Y).hom)) u ?_ ?_ ?_
  · simp only [scalar₂_zero, map_zero, LinearMap.zero_apply]
  · intro f g hf hg
    simp only [scalar₂_add, map_add, LinearMap.add_apply, hf, hg]
  · intro A s x
    exact X.scalar₂_passes_of s x Y

end Extension

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
