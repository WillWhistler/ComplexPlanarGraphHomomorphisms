module

public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Evaluation.Odd.Chains.ActualGenerated
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Words in letters read in an opened category, and their actual ranges (Section 15 and Lemma 13.19)

Section 15: a word is a tensor word `T = T_1 … T_n`, kept with its `K`-cuts; an opened map is actual when it
is a composite of openings of actual maps of the palette, of the balancing projections of actual separability
idempotents, and of their adjoints; a supported actual map is the restriction of an actual map to the ranges of
actual orthogonal projections at its two ends, and a range is given by an isometry.

For a reading `read : L → C` of letters in a `ℂ`-linear monoidal dagger category:

* `ReadWords.Words read`: the bracketed words in the letters with the maps of `C` between their
  readings (the induced category); its monoidal, linear and dagger structure are those of `C`
  (`ReadWords.dagger`);
* `ReadWords.functor read`: for `C` the bimodules over a reference, the reading as a unitary
  monoidal functor (`BimFunctor`) with identity tensorators;
* `ReadWords.actualProj act`: the self-adjoint ranges whose projection is actual, a monoidal
  property; `ReadWords.rangeAct act`: the maps of such ranges whose underlying map is actual, an
  actual class; `ReadWords.rangeAct_finite`: whole finite type passes from `act` to it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.ComplexDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section WordsCat

variable {L : Type} (read : L → C)

/-- **The words in the letters**, with the maps of `C` between their readings. -/
abbrev Words := InducedCategory C (Words.real read)

variable {read}

/-- The tensor product, unit and structure morphisms on `Words read`. -/
instance wordsMonoidalStruct : MonoidalCategoryStruct (Words read) where
  tensorObj X Y := Word.tensor X Y
  whiskerLeft X _ _ f := InducedCategory.homMk (Words.real read X ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Words.real read Y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := Word.empty
  associator X Y Z :=
    InducedCategory.isoMk (α_ (Words.real read X) (Words.real read Y) (Words.real read Z))
  leftUnitor X := InducedCategory.isoMk (λ_ (Words.real read X))
  rightUnitor X := InducedCategory.isoMk (ρ_ (Words.real read X))

/-- The underlying map of a left whiskering of words is the left whiskering of realizations. -/
@[simp] theorem whiskerLeft_hom (X : Words read) {Y Z : Words read} (f : Y ⟶ Z) :
    (X ◁ f).hom = Words.real read X ◁ f.hom := rfl
/-- The underlying map of a right whiskering of words is the right whiskering of realizations. -/
@[simp] theorem whiskerRight_hom {X Y : Words read} (f : X ⟶ Y) (Z : Words read) :
    (f ▷ Z).hom = f.hom ▷ Words.real read Z := rfl
/-- The underlying map of a tensor product of word maps is the tensor product. -/
@[simp] theorem tensorHom_hom {X Y X' Y' : Words read} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl
/-- The underlying map of the associator of words is the associator of realizations. -/
@[simp] theorem associator_hom_hom (X Y Z : Words read) :
    (α_ X Y Z).hom.hom = (α_ (Words.real read X) (Words.real read Y) (Words.real read Z)).hom := rfl
/-- The underlying map of the inverse associator of words is the inverse associator of
    realizations. -/
@[simp] theorem associator_inv_hom (X Y Z : Words read) :
    (α_ X Y Z).inv.hom = (α_ (Words.real read X) (Words.real read Y) (Words.real read Z)).inv := rfl
/-- The underlying map of the left unitor of words is the left unitor of the realization. -/
@[simp] theorem leftUnitor_hom_hom (X : Words read) :
    (λ_ X).hom.hom = (λ_ (Words.real read X)).hom := rfl
/-- The underlying map of the inverse left unitor of words is the inverse left unitor. -/
@[simp] theorem leftUnitor_inv_hom (X : Words read) :
    (λ_ X).inv.hom = (λ_ (Words.real read X)).inv := rfl
/-- The underlying map of the right unitor of words is the right unitor of the realization. -/
@[simp] theorem rightUnitor_hom_hom (X : Words read) :
    (ρ_ X).hom.hom = (ρ_ (Words.real read X)).hom := rfl
/-- The underlying map of the inverse right unitor of words is the inverse right unitor. -/
@[simp] theorem rightUnitor_inv_hom (X : Words read) :
    (ρ_ X).inv.hom = (ρ_ (Words.real read X)).inv := rfl

/-- The monoidal structure on `Words read`. -/
instance wordsMonoidal : MonoidalCategory (Words read) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => by ext; exact id_tensorHom_id _ _)
    (id_tensorHom := fun _ _ _ _ => by ext; exact id_tensorHom _ _)
    (tensorHom_id := fun _ _ => by ext; exact tensorHom_id _ _)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => by ext; exact tensorHom_comp_tensorHom _ _ _ _)
    (associator_naturality := fun _ _ _ => by ext; exact associator_naturality _ _ _)
    (leftUnitor_naturality := fun _ => by
      ext; simp only [InducedCategory.comp_hom, tensorHom_hom, leftUnitor_hom_hom,
        InducedCategory.id_hom]; monoidal)
    (rightUnitor_naturality := fun _ => by
      ext; simp only [InducedCategory.comp_hom, tensorHom_hom, rightUnitor_hom_hom,
        InducedCategory.id_hom]; monoidal)
    (pentagon := fun _ _ _ _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom,
        associator_hom_hom]; monoidal)
    (triangle := fun _ _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom,
        associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)

/-- The underlying map of a sum of word maps is the sum. -/
@[simp] theorem add_hom {X Y : Words read} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
/-- The underlying map of the zero word map is zero. -/
@[simp] theorem zero_hom {X Y : Words read} : (0 : X ⟶ Y).hom = 0 := rfl
/-- The underlying map of a scalar multiple of a word map is the scalar multiple. -/
@[simp] theorem smul_hom {X Y : Words read} (c : ℂ) (f : X ⟶ Y) : (c • f).hom = c • f.hom := rfl

/-- The tensor product on `Words read` is additive in each variable. -/
instance wordsMonoidalPreadditive : MonoidalPreadditive (Words read) where
  whiskerLeft_zero := by intros; ext; exact MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := by intros; ext; exact MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := by intros; ext; exact MonoidalPreadditive.whiskerLeft_add _ _
  add_whiskerRight := by intros; ext; exact MonoidalPreadditive.add_whiskerRight _ _

/-- The tensor product on `Words read` is `ℂ`-linear in each variable. -/
instance wordsMonoidalLinear : MonoidalLinear ℂ (Words read) where
  whiskerLeft_smul := by intros; ext; exact MonoidalLinear.whiskerLeft_smul _ _ _
  smul_whiskerRight := by intros; ext; exact MonoidalLinear.smul_whiskerRight _ _ _

variable (read) in
/-- **The dagger of the words**: the adjoint of `C`. -/
def dagger (d : MonoidalDagger C) : MonoidalDagger (Words read) where
  adjoint :=
    { toFun := fun f => InducedCategory.homMk (d.adjoint f.hom)
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
  adjoint_adjoint f := by ext; exact d.adjoint_adjoint _
  adjoint_comp f g := by ext; exact d.adjoint_comp _ _
  adjoint_id X := by ext; exact d.adjoint_id _
  adjoint_whiskerLeft X _ _ f := by ext; exact d.adjoint_whiskerLeft _ _
  adjoint_whiskerRight f Z := by ext; exact d.adjoint_whiskerRight _ _
  adjoint_associator X Y Z := by ext; exact d.adjoint_associator _ _ _
  adjoint_leftUnitor X := by ext; exact d.adjoint_leftUnitor _
  adjoint_rightUnitor X := by ext; exact d.adjoint_rightUnitor _

/-- The underlying map of the adjoint of a word map is the adjoint. -/
@[simp] theorem dagger_adjoint_hom (d : MonoidalDagger C) {X Y : Words read} (f : X ⟶ Y) :
    ((dagger read d).adjoint f).hom = d.adjoint f.hom := rfl

end WordsCat

section Functor

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}

variable (read : L → BimCat F) in
/-- **The reading of words in the bimodules** as a unitary monoidal functor. -/
def functor : BimFunctor (dagger read (BimCat.bimMonoidalDagger (F := F))) F where
  obj X := Words.real read X
  map :=
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  injective h := InducedCategory.hom_ext h
  map_id _ := rfl
  map_comp _ _ := rfl
  map_adjoint _ := rfl
  μ _ _ := Iso.refl _
  μ_unitary _ _ := BimHom.ext Matrix.conjTranspose_one
  ε := Iso.refl _
  ε_unitary := BimHom.ext Matrix.conjTranspose_one
  map_tensor f g := by
    change f.hom ⊗ₘ g.hom = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    simp
  map_associator X Y Z := by
    change (α_ _ _ _).hom = 𝟙 _ ≫ (𝟙 _ ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ 𝟙 _) ≫ 𝟙 _
    simp
  map_leftUnitor X := by
    change (λ_ _).hom = 𝟙 _ ≫ (𝟙 _ ▷ _) ≫ (λ_ _).hom
    simp
  map_rightUnitor X := by
    change (ρ_ _).hom = 𝟙 _ ≫ (_ ◁ 𝟙 _) ≫ (ρ_ _).hom
    simp

end Functor

section Ranges

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (act : ActualClass d)

/-- **The self-adjoint ranges with an actual projection.** -/
def actualProj : ObjectProperty (DaggerKaroubi d.toComplexDagger) := fun X => X.obj.p ∈ act.actual

/-- The property `actualProj act` contains the unit and is closed under the tensor product. -/
instance actualProj_monoidal : (actualProj act).IsMonoidal where
  prop_unit := act.id_mem _
  prop_tensor X Y hX hY := by
    change X.obj.p ⊗ₘ Y.obj.p ∈ act.actual
    rw [MonoidalCategory.tensorHom_def]
    exact act.comp_mem (act.whiskerRight_mem _ hX) (act.whiskerLeft_mem _ hY)

/-- The ranges with an actual projection, with the dagger of the ranges. -/
abbrev rangeDagger : MonoidalDagger (actualProj act).FullSubcategory :=
  (DaggerKaroubi.monoidalDagger d).fullSubcategory (actualProj act)

/-- The underlying map of a map of ranges. -/
abbrev under {X Y : (actualProj act).FullSubcategory} (f : X ⟶ Y) : X.obj.obj.X ⟶ Y.obj.obj.X :=
  f.hom.hom.f

/-- The underlying map of actual projections is injective. -/
theorem under_injective {X Y : (actualProj act).FullSubcategory} :
    Function.Injective (under act (X := X) (Y := Y)) := fun _ _ h =>
  (actualProj act).ι.map_injective (DaggerKaroubi.underlying_injective d.toComplexDagger h)

/-- **The actual maps of the ranges**: those with an actual underlying map. -/
def rangeAct : ActualClass (rangeDagger act) where
  actual {X Y} := {f | under act f ∈ act.actual}
  id_mem X := X.property
  comp_mem hf hg := act.comp_mem hf hg
  whiskerLeft_mem X {Y Z} f hf := by
    change X.obj.obj.p ⊗ₘ f.hom.hom.f ∈ act.actual
    rw [MonoidalCategory.tensorHom_def]
    exact act.comp_mem (act.whiskerRight_mem _ X.property) (act.whiskerLeft_mem _ hf)
  whiskerRight_mem {X Y} f Z hf := by
    change f.hom.hom.f ⊗ₘ Z.obj.obj.p ∈ act.actual
    rw [MonoidalCategory.tensorHom_def]
    exact act.comp_mem (act.whiskerRight_mem _ hf) (act.whiskerLeft_mem _ Z.property)
  adjoint_mem hf := act.adjoint_mem hf
  associator_mem X Y Z := by
    change ((X.obj.obj.p ⊗ₘ Y.obj.obj.p) ⊗ₘ Z.obj.obj.p) ≫
      (α_ X.obj.obj.X Y.obj.obj.X Z.obj.obj.X).hom ∈ act.actual
    exact act.comp_mem ((actualProj_monoidal act).prop_tensor _ _
      ((actualProj_monoidal act).prop_tensor _ _ X.property Y.property) Z.property)
      (act.associator_mem _ _ _)
  leftUnitor_mem X := by
    change (𝟙 (𝟙_ C) ⊗ₘ X.obj.obj.p) ≫ (λ_ X.obj.obj.X).hom ∈ act.actual
    rw [MonoidalCategory.tensorHom_def]
    exact act.comp_mem (act.comp_mem (act.whiskerRight_mem _ (act.id_mem _))
      (act.whiskerLeft_mem _ X.property)) (act.leftUnitor_mem _)
  rightUnitor_mem X := by
    change (X.obj.obj.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X.obj.obj.X).hom ∈ act.actual
    rw [MonoidalCategory.tensorHom_def]
    exact act.comp_mem (act.comp_mem (act.whiskerRight_mem _ X.property)
      (act.whiskerLeft_mem _ (act.id_mem _))) (act.rightUnitor_mem _)

/-- **Whole finite type passes to the actual ranges**: the underlying map is injective and linear. -/
theorem rangeAct_finite (h : ActualFiniteRays act) : ActualFiniteRays (rangeAct act) := by
  intro X Y
  let U : (X ⟶ Y) →ₗ[ℂ] (X.obj.obj.X ⟶ Y.obj.obj.X) :=
    { toFun := under act
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ((h X.obj.obj.X Y.obj.obj.X).preimage (f := fun L => L.map U) ?_).subset ?_
  · intro L₁ _ L₂ _ e
    have hinj : Function.Injective U := under_injective act
    exact Submodule.map_injective_of_injective hinj e
  · rintro L ⟨f, hf, hf0, rfl⟩
    refine ⟨U f, hf, fun h0 => hf0 (under_injective act (h0.trans (map_zero U).symm)), ?_⟩
    change (ℂ ∙ f).map U = ℂ ∙ U f
    rw [Submodule.map_span, Set.image_singleton]

end Ranges

end SymPlGH.Evaluation.Odd.Chains.ReadWords
