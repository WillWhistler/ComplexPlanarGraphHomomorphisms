module

public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory

@[expose] public section

attribute [local simp] Function.swap

/-!
# Words realized in the bimodules over the reference, and the categories of spaces of their maps

See Lemma 13.19 (`F(Y) = K_a ⊗ Y`, with the tensorator `F(Y) ⊗ F(Z) → F(YZ)` unitary on the balanced
range, successive tensorators agreeing by associativity, and the regular bimodule as unit) and Section 43 (the
realization in bimodules over the reference, with the balanced product and its unitary identifications
suppressed).

Bimodules attached to the words in one letter, with unitary tensorators and a unitary unit comparison
(`WordBims`), form a monoidal dagger category on the words (`WordBims.Img`): the maps are the maps of
bimodules, the tensor of maps is conjugated by the tensorators, and the coherence maps are the
coherence maps of the bimodules conjugated by the tensorators (`assocIso`, `leftUnitorIso`,
`rightUnitorIso`), so the monoidal laws are those of the bimodules. Subspaces of the maps closed under
the operations (`WordBims.Spaces`) give a monoidal dagger subcategory (`Spaces.Cat`), realized in the
bimodules by the inclusion (`Spaces.functor`), with the trace row states and finite Hom spaces of the
bimodules.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.ComplexDagger
open BimWordRealization (adj_comp adj_adj adj_tensorHom)

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Bimodules attached to the words**, with unitary tensorators and a unitary unit comparison. -/
structure WordBims (F : RefFrobenius K) where
  obj : Word Unit → BimCat F
  μ : ∀ U V : Word Unit, obj U ⊗ obj V ≅ obj (.tensor U V)
  μ_unitary : ∀ U V, BimCat.adj (μ U V).hom = (μ U V).inv
  ε : 𝟙_ (BimCat F) ≅ obj .empty
  ε_unitary : BimCat.adj ε.hom = ε.inv

namespace WordBims

variable (W : WordBims F)

/-- The words, with the maps of bimodules between their images. -/
structure Img (W : WordBims F) where
  /-- The word. -/
  word : Word Unit

/-- The adjoint of the inverse tensorator of the word image is the tensorator. -/
theorem adj_μ_inv (U V : Word Unit) : BimCat.adj (W.μ U V).inv = (W.μ U V).hom := by
  rw [← W.μ_unitary, adj_adj]

/-- The adjoint of the inverse unitor of the word image is the unitor. -/
theorem adj_ε_inv : BimCat.adj W.ε.inv = W.ε.hom := by
  rw [← W.ε_unitary, adj_adj]

/-- The category structure on `W.Img`. -/
instance category : Category W.Img where
  Hom X Y := W.obj X.word ⟶ W.obj Y.word
  id X := 𝟙 (W.obj X.word)
  comp f g := (f ≫ g : W.obj _ ⟶ _)
  id_comp f := Category.id_comp (obj := BimCat F) f
  comp_id f := Category.comp_id (obj := BimCat F) f
  assoc f g h := Category.assoc (obj := BimCat F) f g h

/-- The map of bimodules of a map. -/
abbrev hom {W : WordBims F} {X Y : W.Img} (f : X ⟶ Y) : W.obj X.word ⟶ W.obj Y.word := f

/-- `W.Img` is a preadditive category. -/
instance preadditive : Preadditive W.Img where
  homGroup X Y := inferInstanceAs (AddCommGroup (W.obj X.word ⟶ W.obj Y.word))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := BimCat F) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := BimCat F) _ _ _ f g h

/-- `W.Img` is a `ℂ`-linear category. -/
instance linear : Linear ℂ W.Img where
  homModule X Y := inferInstanceAs (Module ℂ (W.obj X.word ⟶ W.obj Y.word))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := BimCat F) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := BimCat F) _ _ _ f r g

/-- The tensor of maps conjugated by the tensorators. -/
def tensorMap {U V U' V' : Word Unit} (f : W.obj U ⟶ W.obj V) (g : W.obj U' ⟶ W.obj V') :
    W.obj (.tensor U U') ⟶ W.obj (.tensor V V') :=
  (W.μ U U').inv ≫ (f ⊗ₘ g) ≫ (W.μ V V').hom

/-- The conjugated tensor of maps is the conjugated right whiskering followed by the conjugated
left whiskering. -/
theorem tensorMap_eq_comp {U V U' V' : Word Unit} (f : W.obj U ⟶ W.obj V) (g : W.obj U' ⟶ W.obj V') :
    W.tensorMap f g = W.tensorMap f (𝟙 (W.obj U')) ≫ W.tensorMap (𝟙 (W.obj V)) g := by
  simp only [tensorMap, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]

/-- The associator conjugated by the tensorators. -/
def assocIso (U V Z : Word Unit) : W.obj (.tensor (.tensor U V) Z) ≅ W.obj (.tensor U (.tensor V Z)) :=
  (((W.μ _ _).symm ≪≫ ((W.μ U V).symm ⊗ᵢ Iso.refl _)) ≪≫ α_ (W.obj U) (W.obj V) (W.obj Z)
    ≪≫ ((Iso.refl _ ⊗ᵢ W.μ V Z) ≪≫ W.μ _ _))

/-- The left unitor conjugated by the tensorators. -/
def leftUnitorIso (U : Word Unit) : W.obj (.tensor .empty U) ≅ W.obj U :=
  (((W.μ _ _).symm ≪≫ (W.ε.symm ⊗ᵢ Iso.refl _)) ≪≫ λ_ (W.obj U))

/-- The right unitor conjugated by the tensorators. -/
def rightUnitorIso (U : Word Unit) : W.obj (.tensor U .empty) ≅ W.obj U :=
  (((W.μ _ _).symm ≪≫ (Iso.refl _ ⊗ᵢ W.ε.symm)) ≪≫ ρ_ (W.obj U))

/-- An isomorphism of bimodules as an isomorphism of the image. -/
def isoImg {X Y : W.Img} (e : W.obj X.word ≅ W.obj Y.word) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The tensor product, unit and structure morphisms on `W.Img`. -/
instance monoidalStruct : MonoidalCategoryStruct W.Img where
  tensorObj X Y := ⟨.tensor X.word Y.word⟩
  whiskerLeft X _ _ f := W.tensorMap (𝟙 (W.obj X.word)) (hom f)
  whiskerRight f Y := W.tensorMap (hom f) (𝟙 (W.obj Y.word))
  tensorHom f g := W.tensorMap (hom f) (hom g)
  tensorUnit := ⟨.empty⟩
  associator X Y Z := W.isoImg (W.assocIso X.word Y.word Z.word)
  leftUnitor X := W.isoImg (W.leftUnitorIso X.word)
  rightUnitor X := W.isoImg (W.rightUnitorIso X.word)

/-- The forgetful functor to the bimodules. -/
def forget : W.Img ⥤ BimCat F where
  obj X := W.obj X.word
  map f := hom f

/-- `W.forget` is a faithful functor. -/
instance forget_faithful : W.forget.Faithful where
  map_injective h := h

/-- The comparison data of the image with the bimodules. -/
def inducing : Monoidal.InducingFunctorData W.forget where
  μIso X Y := W.μ X.word Y.word
  whiskerLeft_eq X _ _ f := by
    change (W.μ _ _).inv ≫ (𝟙 _ ⊗ₘ hom f) ≫ (W.μ _ _).hom = _
    rw [MonoidalCategory.id_tensorHom]; rfl
  whiskerRight_eq f Y := by
    change (W.μ _ _).inv ≫ (hom f ⊗ₘ 𝟙 _) ≫ (W.μ _ _).hom = _
    rw [MonoidalCategory.tensorHom_id]; rfl
  tensorHom_eq _ _ := rfl
  εIso := W.ε
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- The monoidal structure on `W.Img`. -/
instance monoidal : MonoidalCategory W.Img := Monoidal.induced W.forget W.inducing

/-- The left whiskering in the word image is computed through the tensorators. -/
theorem whiskerLeft_def (X : W.Img) {Y Z : W.Img} (f : Y ⟶ Z) :
    hom (X ◁ f) = (W.μ X.word Y.word).inv ≫ (W.obj X.word ◁ hom f) ≫ (W.μ X.word Z.word).hom := by
  change (W.μ _ _).inv ≫ (𝟙 _ ⊗ₘ hom f) ≫ (W.μ _ _).hom = _
  rw [MonoidalCategory.id_tensorHom]

/-- The right whiskering in the word image is computed through the tensorators. -/
theorem whiskerRight_def {X Y : W.Img} (f : X ⟶ Y) (Z : W.Img) :
    hom (f ▷ Z) = (W.μ X.word Z.word).inv ≫ (hom f ▷ W.obj Z.word) ≫ (W.μ Y.word Z.word).hom := by
  change (W.μ _ _).inv ≫ (hom f ⊗ₘ 𝟙 _) ≫ (W.μ _ _).hom = _
  rw [MonoidalCategory.tensorHom_id]

/-- The tensor product of morphisms in the word image is the tensor map of their underlying
    morphisms. -/
theorem tensorHom_def {X Y X' Y' : W.Img} (f : X ⟶ Y) (g : X' ⟶ Y') :
    hom (f ⊗ₘ g) = W.tensorMap (hom f) (hom g) := rfl

/-- The tensor product on `W.Img` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive W.Img where
  whiskerLeft_zero {X Y Z} := by
    change hom (X ◁ (0 : Y ⟶ Z)) = 0
    rw [whiskerLeft_def]
    change _ ≫ (W.obj X.word ◁ (0 : W.obj Y.word ⟶ W.obj Z.word)) ≫ _ = 0
    simp
  zero_whiskerRight {X Y Z} := by
    change hom ((0 : Y ⟶ Z) ▷ X) = 0
    rw [whiskerRight_def]
    change _ ≫ ((0 : W.obj Y.word ⟶ W.obj Z.word) ▷ W.obj X.word) ≫ _ = 0
    simp
  whiskerLeft_add {X Y Z} f g := by
    change hom (X ◁ (f + g)) = hom (X ◁ f) + hom (X ◁ g)
    rw [whiskerLeft_def, whiskerLeft_def, whiskerLeft_def]
    change _ ≫ (W.obj X.word ◁ (hom f + hom g)) ≫ _ = _
    simp
  add_whiskerRight {X Y Z} f g := by
    change hom ((f + g) ▷ X) = hom (f ▷ X) + hom (g ▷ X)
    rw [whiskerRight_def, whiskerRight_def, whiskerRight_def]
    change _ ≫ ((hom f + hom g) ▷ W.obj X.word) ≫ _ = _
    simp

/-- The tensor product on `W.Img` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ W.Img where
  whiskerLeft_smul X {Y Z} r f := by
    change hom (X ◁ (r • f)) = r • hom (X ◁ f)
    rw [whiskerLeft_def, whiskerLeft_def]
    change _ ≫ (W.obj X.word ◁ (r • hom f)) ≫ _ = _
    simp
  smul_whiskerRight r {Y Z} f X := by
    change hom ((r • f) ▷ X) = r • hom (f ▷ X)
    rw [whiskerRight_def, whiskerRight_def]
    change _ ≫ ((r • hom f) ▷ W.obj X.word) ≫ _ = _
    simp

/-- The adjoint of the associativity isomorphism is its inverse. -/
theorem adj_assocIso (U V Z : Word Unit) :
    BimCat.adj (W.assocIso U V Z).hom = (W.assocIso U V Z).inv := by
  simp only [assocIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, tensorIso_hom,
    tensorIso_inv, Iso.refl_hom, Iso.refl_inv, adj_comp, Category.assoc]
  rw [adj_tensorHom, adj_tensorHom, W.μ_unitary, W.adj_μ_inv, W.adj_μ_inv, W.μ_unitary]
  change _ ≫ _ ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (α_ _ _ _).hom ≫ _ ≫ _ = _
  rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_associator]
  have h1 : BimCat.adj (𝟙 (W.obj U)) = 𝟙 (W.obj U) := (BimCat.bimMonoidalDagger (F := F)).adjoint_id _
  have h2 : BimCat.adj (𝟙 (W.obj Z)) = 𝟙 (W.obj Z) := (BimCat.bimMonoidalDagger (F := F)).adjoint_id _
  rw [h1, h2]

/-- The adjoint of the left unitor isomorphism is its inverse. -/
theorem adj_leftUnitorIso (U : Word Unit) :
    BimCat.adj (W.leftUnitorIso U).hom = (W.leftUnitorIso U).inv := by
  simp only [leftUnitorIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, tensorIso_hom,
    tensorIso_inv, Iso.refl_hom, Iso.refl_inv, adj_comp, Category.assoc]
  rw [adj_tensorHom, W.adj_μ_inv, W.adj_ε_inv]
  change (BimCat.bimMonoidalDagger (F := F)).adjoint (λ_ _).hom ≫ _ ≫ _ = _
  rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_leftUnitor]
  have h1 : BimCat.adj (𝟙 (W.obj U)) = 𝟙 (W.obj U) := (BimCat.bimMonoidalDagger (F := F)).adjoint_id _
  rw [h1]

/-- The adjoint of the right unitor isomorphism is its inverse. -/
theorem adj_rightUnitorIso (U : Word Unit) :
    BimCat.adj (W.rightUnitorIso U).hom = (W.rightUnitorIso U).inv := by
  simp only [rightUnitorIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, tensorIso_hom,
    tensorIso_inv, Iso.refl_hom, Iso.refl_inv, adj_comp, Category.assoc]
  rw [adj_tensorHom, W.adj_μ_inv, W.adj_ε_inv]
  change (BimCat.bimMonoidalDagger (F := F)).adjoint (ρ_ _).hom ≫ _ ≫ _ = _
  rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_rightUnitor]
  have h1 : BimCat.adj (𝟙 (W.obj U)) = 𝟙 (W.obj U) := (BimCat.bimMonoidalDagger (F := F)).adjoint_id _
  rw [h1]

/-- **The adjoint of the image**: the conjugate transpose. -/
def dagger : SymPlGH.MonoidalDagger W.Img where
  adjoint {X Y} := (BimCat.bimMonoidalDagger (F := F)).adjoint (X := W.obj X.word) (Y := W.obj Y.word)
  adjoint_adjoint f := (BimCat.bimMonoidalDagger (F := F)).adjoint_adjoint (hom f)
  adjoint_comp f g := (BimCat.bimMonoidalDagger (F := F)).adjoint_comp (hom f) (hom g)
  adjoint_id X := (BimCat.bimMonoidalDagger (F := F)).adjoint_id (W.obj X.word)
  adjoint_whiskerLeft X {Y Z} f := by
    change BimCat.adj (hom (X ◁ f)) = hom (X ◁ BimCat.adj (hom f))
    rw [whiskerLeft_def, whiskerLeft_def]
    change BimCat.bimMonoidalDagger.adjoint _ = _
    simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerLeft, Category.assoc]
    change BimCat.adj _ ≫ _ ≫ BimCat.adj _ = _
    rw [W.μ_unitary, W.adj_μ_inv]
    rfl
  adjoint_whiskerRight {X Y} f Z := by
    change BimCat.adj (hom (f ▷ Z)) =
      hom (MonoidalCategoryStruct.whiskerRight (C := W.Img) (X₁ := Y) (X₂ := X) (BimCat.adj (hom f)) Z)
    rw [whiskerRight_def, whiskerRight_def]
    change BimCat.bimMonoidalDagger.adjoint _ = _
    simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerRight, Category.assoc]
    change BimCat.adj _ ≫ _ ≫ BimCat.adj _ = _
    rw [W.μ_unitary, W.adj_μ_inv]
    rfl
  adjoint_associator X Y Z := W.adj_assocIso X.word Y.word Z.word
  adjoint_leftUnitor X := W.adj_leftUnitorIso X.word
  adjoint_rightUnitor X := W.adj_rightUnitorIso X.word

/-- **The image as a unitary monoidal functor into the bimodules.** -/
def functor : BimFunctor W.dagger F where
  obj X := W.obj X.word
  map :=
    { toFun := fun f => hom f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  injective h := h
  map_id _ := rfl
  map_comp _ _ := rfl
  map_adjoint _ := rfl
  μ X Y := W.μ X.word Y.word
  μ_unitary X Y := W.μ_unitary X.word Y.word
  ε := W.ε
  ε_unitary := W.ε_unitary
  map_tensor _ _ := rfl
  map_associator X Y Z := by
    change (W.assocIso X.word Y.word Z.word).hom = _
    simp only [assocIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc]
    rfl
  map_leftUnitor X := by
    change (W.leftUnitorIso X.word).hom = _
    simp only [leftUnitorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      MonoidalCategory.tensorHom_id, Category.assoc]
    rfl
  map_rightUnitor X := by
    change (W.rightUnitorIso X.word).hom = _
    simp only [rightUnitorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      MonoidalCategory.id_tensorHom, Category.assoc]
    rfl

/-! ### Subspaces of the maps closed under the operations -/

/-- **Subspaces of the maps of the image closed under the operations of a monoidal dagger
category**: identities, composition, adjoints, the conjugated whiskerings and the conjugated
coherence maps. -/
structure Spaces (W : WordBims F) where
  S : ∀ U V : Word Unit, Submodule ℂ (W.obj U ⟶ W.obj V)
  id_mem : ∀ U, 𝟙 (W.obj U) ∈ S U U
  comp_mem : ∀ {U V Z : Word Unit} {f : W.obj U ⟶ W.obj V} {g : W.obj V ⟶ W.obj Z},
    f ∈ S U V → g ∈ S V Z → f ≫ g ∈ S U Z
  adjoint_mem : ∀ {U V : Word Unit} {f : W.obj U ⟶ W.obj V}, f ∈ S U V → BimCat.adj f ∈ S V U
  rtensor_mem : ∀ {U V : Word Unit} (Z : Word Unit) {f : W.obj U ⟶ W.obj V}, f ∈ S U V →
    W.tensorMap f (𝟙 (W.obj Z)) ∈ S (.tensor U Z) (.tensor V Z)
  ltensor_mem : ∀ (Z : Word Unit) {U V : Word Unit} {g : W.obj U ⟶ W.obj V}, g ∈ S U V →
    W.tensorMap (𝟙 (W.obj Z)) g ∈ S (.tensor Z U) (.tensor Z V)
  assoc_mem : ∀ U V Z, (W.assocIso U V Z).hom ∈ S _ _
  leftUnitor_mem : ∀ U, (W.leftUnitorIso U).hom ∈ S _ _
  rightUnitor_mem : ∀ U, (W.rightUnitorIso U).hom ∈ S _ _

namespace Spaces

variable {W} (𝒮 : Spaces W)

/-- The spaces are closed under the conjugated tensor products. -/
theorem tensor_mem {U V U' V' : Word Unit} {f : W.obj U ⟶ W.obj V} {g : W.obj U' ⟶ W.obj V'}
    (hf : f ∈ 𝒮.S U V) (hg : g ∈ 𝒮.S U' V') : W.tensorMap f g ∈ 𝒮.S (.tensor U U') (.tensor V V') := by
  rw [W.tensorMap_eq_comp]
  exact 𝒮.comp_mem (𝒮.rtensor_mem U' hf) (𝒮.ltensor_mem V hg)

/-- The maps of the spaces as a property of the maps of the image. -/
def prop : MorphismProperty W.Img := fun X Y f => hom f ∈ 𝒮.S X.word Y.word

/-- The word-image property is closed under composition and contains identities. -/
instance prop_isMultiplicative : 𝒮.prop.IsMultiplicative where
  id_mem X := 𝒮.id_mem X.word
  comp_mem _ _ hf hg := 𝒮.comp_mem hf hg

/-- The word-image property is closed under the tensor product. -/
instance prop_isMonoidalStable : 𝒮.prop.IsMonoidalStable where
  whiskerLeft X _ _ _ hg := 𝒮.ltensor_mem X.word hg
  whiskerRight _ hf Y := 𝒮.rtensor_mem Y.word hf
  associator_hom_mem X Y Z := 𝒮.assoc_mem X.word Y.word Z.word
  associator_inv_mem X Y Z := by
    change (W.assocIso X.word Y.word Z.word).inv ∈ _
    rw [← W.adj_assocIso]
    exact 𝒮.adjoint_mem (𝒮.assoc_mem _ _ _)
  leftUnitor_hom_mem X := 𝒮.leftUnitor_mem X.word
  leftUnitor_inv_mem X := by
    change (W.leftUnitorIso X.word).inv ∈ _
    rw [← W.adj_leftUnitorIso]
    exact 𝒮.adjoint_mem (𝒮.leftUnitor_mem _)
  rightUnitor_hom_mem X := 𝒮.rightUnitor_mem X.word
  rightUnitor_inv_mem X := by
    change (W.rightUnitorIso X.word).inv ∈ _
    rw [← W.adj_rightUnitorIso]
    exact 𝒮.adjoint_mem (𝒮.rightUnitor_mem _)

/-- **The category of the spaces**: the words with the maps of the spaces. -/
abbrev Cat := WideSubcategory 𝒮.prop

/-- The map of bimodules of a map of the spaces. -/
abbrev val {X Y : 𝒮.Cat} (f : X ⟶ Y) : W.obj X.obj.word ⟶ W.obj Y.obj.word := f.hom

/-- Taking the underlying matrix of a morphism of the category of spaces is injective. -/
theorem val_injective {X Y : 𝒮.Cat} : Function.Injective (𝒮.val (X := X) (Y := Y)) :=
  fun _ _ h => WideSubcategory.hom_ext _ h

/-- The underlying matrix of a morphism of the category of spaces lies in the space of maps between
    the words. -/
theorem val_mem {X Y : 𝒮.Cat} (f : X ⟶ Y) : 𝒮.val f ∈ 𝒮.S X.obj.word Y.obj.word := f.2

variable (X Y : 𝒮.Cat)

/-- The zero of `X ⟶ Y`. -/
instance homZero : Zero (X ⟶ Y) := ⟨⟨0, (𝒮.S _ _).zero_mem⟩⟩
/-- Addition on `X ⟶ Y`. -/
instance homAdd : Add (X ⟶ Y) := ⟨fun f g => ⟨f.hom + g.hom, (𝒮.S _ _).add_mem f.2 g.2⟩⟩
/-- Scalar multiplication by `ℂ` on `X ⟶ Y`. -/
instance homSMul : SMul ℂ (X ⟶ Y) := ⟨fun c f => ⟨c • f.hom, (𝒮.S _ _).smul_mem c f.2⟩⟩
/-- Negation on `X ⟶ Y`. -/
instance homNeg : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.hom, (𝒮.S _ _).neg_mem f.2⟩⟩
/-- Subtraction on `X ⟶ Y`. -/
instance homSub : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.hom - g.hom, (𝒮.S _ _).sub_mem f.2 g.2⟩⟩
/-- Scalar multiplication by `ℕ` on `X ⟶ Y`. -/
instance homNSMul : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, nsmul_mem f.2 n⟩⟩
/-- Scalar multiplication by `ℤ` on `X ⟶ Y`. -/
instance homZSMul : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, zsmul_mem f.2 n⟩⟩

/-- The additive group structure on `X ⟶ Y`. -/
instance homGroup : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup (𝒮.val (X := X) (Y := Y)) 𝒮.val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The map of bimodules as an additive map. -/
def valAddHom : (X ⟶ Y) →+ (W.obj X.obj.word ⟶ W.obj Y.obj.word) where
  toFun := 𝒮.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `ℂ`-module structure on `X ⟶ Y`. -/
instance homModule : Module ℂ (X ⟶ Y) :=
  Function.Injective.module ℂ (𝒮.valAddHom X Y) 𝒮.val_injective (fun _ _ => rfl)

/-- The map of bimodules as a linear map. -/
def valLinear : (X ⟶ Y) →ₗ[ℂ] (W.obj X.obj.word ⟶ W.obj Y.obj.word) where
  toFun := 𝒮.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X Y}

/-- `𝒮.Cat` is a preadditive category. -/
instance preadditive : Preadditive 𝒮.Cat where
  homGroup X Y := 𝒮.homGroup X Y
  add_comp _ _ _ f g h := WideSubcategory.hom_ext _
    (Preadditive.add_comp (C := BimCat F) _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := WideSubcategory.hom_ext _
    (Preadditive.comp_add (C := BimCat F) _ _ _ f.hom g.hom h.hom)

/-- `𝒮.Cat` is a `ℂ`-linear category. -/
instance linear : Linear ℂ 𝒮.Cat where
  homModule X Y := 𝒮.homModule X Y
  smul_comp _ _ _ r f g := WideSubcategory.hom_ext _ (Linear.smul_comp (C := BimCat F) _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := WideSubcategory.hom_ext _ (Linear.comp_smul (C := BimCat F) _ _ _ f.hom r g.hom)

/-- The tensor product on `𝒮.Cat` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive 𝒮.Cat where
  whiskerLeft_zero := WideSubcategory.hom_ext _ (MonoidalPreadditive.whiskerLeft_zero (C := W.Img))
  zero_whiskerRight := WideSubcategory.hom_ext _ (MonoidalPreadditive.zero_whiskerRight (C := W.Img))
  whiskerLeft_add f g := WideSubcategory.hom_ext _
    (MonoidalPreadditive.whiskerLeft_add (C := W.Img) f.hom g.hom)
  add_whiskerRight f g := WideSubcategory.hom_ext _
    (MonoidalPreadditive.add_whiskerRight (C := W.Img) f.hom g.hom)

/-- The tensor product on `𝒮.Cat` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ 𝒮.Cat where
  whiskerLeft_smul X _ _ r f := WideSubcategory.hom_ext _
    (MonoidalLinear.whiskerLeft_smul (C := W.Img) X.obj r f.hom)
  smul_whiskerRight r _ _ f X := WideSubcategory.hom_ext _
    (MonoidalLinear.smul_whiskerRight (C := W.Img) r f.hom X.obj)

/-- **The adjoint of the category of the spaces.** -/
def dagger : SymPlGH.MonoidalDagger 𝒮.Cat where
  adjoint :=
    { toFun := fun f => ⟨W.dagger.adjoint f.hom, 𝒮.adjoint_mem f.2⟩
      map_add' := fun f g => WideSubcategory.hom_ext _ (map_add W.dagger.adjoint f.hom g.hom)
      map_smul' := fun c f => WideSubcategory.hom_ext _ (map_smulₛₗ W.dagger.adjoint c f.hom) }
  adjoint_adjoint f := WideSubcategory.hom_ext _ (W.dagger.adjoint_adjoint f.hom)
  adjoint_comp f g := WideSubcategory.hom_ext _ (W.dagger.adjoint_comp f.hom g.hom)
  adjoint_id X := WideSubcategory.hom_ext _ (W.dagger.adjoint_id X.obj)
  adjoint_whiskerLeft X _ _ f := WideSubcategory.hom_ext _ (W.dagger.adjoint_whiskerLeft X.obj f.hom)
  adjoint_whiskerRight f X := WideSubcategory.hom_ext _ (W.dagger.adjoint_whiskerRight f.hom X.obj)
  adjoint_associator X Y Z := WideSubcategory.hom_ext _ (W.dagger.adjoint_associator X.obj Y.obj Z.obj)
  adjoint_leftUnitor X := WideSubcategory.hom_ext _ (W.dagger.adjoint_leftUnitor X.obj)
  adjoint_rightUnitor X := WideSubcategory.hom_ext _ (W.dagger.adjoint_rightUnitor X.obj)

/-- **The realization of the category of the spaces in the bimodules**: the inclusion. -/
def functor : BimFunctor 𝒮.dagger F where
  obj X := W.obj X.obj.word
  map :=
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  injective h := WideSubcategory.hom_ext _ h
  map_id _ := rfl
  map_comp _ _ := rfl
  map_adjoint _ := rfl
  μ X Y := W.μ X.obj.word Y.obj.word
  μ_unitary X Y := W.μ_unitary X.obj.word Y.obj.word
  ε := W.ε
  ε_unitary := W.ε_unitary
  map_tensor f g := W.functor.map_tensor f.hom g.hom
  map_associator X Y Z := W.functor.map_associator X.obj Y.obj Z.obj
  map_leftUnitor X := W.functor.map_leftUnitor X.obj
  map_rightUnitor X := W.functor.map_rightUnitor X.obj

/-- The trace row states of the bimodules on the category of the spaces. -/
def rowState (X : 𝒮.Cat) : 𝒮.dagger.toComplexDagger.RowState X where
  functional := (BimCat.bimRowState (W.obj X.obj.word)).functional ∘ₗ 𝒮.valLinear X X
  hermitian a := (BimCat.bimRowState (W.obj X.obj.word)).hermitian a.hom
  positive _ f := (BimCat.bimRowState (W.obj X.obj.word)).positive _ f.hom
  faithful _ f h := WideSubcategory.hom_ext _ ((BimCat.bimRowState (W.obj X.obj.word)).faithful _ f.hom h)

/-- The morphism spaces of the category of spaces are finite-dimensional over `ℂ`. -/
theorem finiteDimensional (X Y : 𝒮.Cat) : FiniteDimensional ℂ (X ⟶ Y) := by
  have := BimCat.bim_finiteDimensional (W.obj X.obj.word) (W.obj Y.obj.word)
  exact FiniteDimensional.of_injective (𝒮.valLinear X Y) 𝒮.val_injective

end Spaces

end WordBims

end SymPlGH.Evaluation.Frames
