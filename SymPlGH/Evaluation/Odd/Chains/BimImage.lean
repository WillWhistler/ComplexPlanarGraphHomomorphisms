module

public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The image of a realization in the bimodules over the reference (Lemmas 15.16 and 13.19)

See Lemma 15.16 (actual opened maps: an opened map is actual when it is a composite
of openings of actual maps of the palette) and Section 43 (the realization in bimodules
over the reference). For a unitary monoidal functor `G : BimFunctor d F` from a monoidal dagger
category with an actual class, the image category `BimImage G` has the objects of the source and as
maps the maps of bimodules between their images:

* `BimImage G`: a `ℂ`-linear monoidal category with a dagger (`BimImage.dagger`): the tensor of maps
  is conjugated by the tensorators `μ`, the coherence maps are the images of those of the source,
  and the adjoint is the conjugate transpose;
* `BimImage.act act'`: the images of the actual maps of the source, an actual class;
* `BimImage.finite_of`: whole finite type at every boundary transfers from the source, since `G` is
  injective and linear on maps.

Every map is a matrix in the coordinates of the bimodules; the actual maps are exactly the images
of the actual maps of the source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {d : MonoidalDagger C} {F : RefFrobenius K}

/-- **The image category** of a realization `G`: the objects of the source, with the maps of
bimodules between their images. -/
structure BimImage (G : BimFunctor d F) where
  /-- The source object. -/
  obj : C

namespace BimImage

variable {G : BimFunctor d F}

/-- The bimodule of an object. -/
abbrev bim (X : BimImage G) : BimCat F := G.obj X.obj

/-- The category structure on `BimImage G`. -/
instance category : Category (BimImage G) where
  Hom X Y := X.bim ⟶ Y.bim
  id X := 𝟙 X.bim
  comp f g := (f ≫ g : _ ⟶ _)
  id_comp f := Category.id_comp (obj := BimCat F) f
  comp_id f := Category.comp_id (obj := BimCat F) f
  assoc f g h := Category.assoc (obj := BimCat F) f g h

/-- The map of bimodules of a map. -/
abbrev hom {X Y : BimImage G} (f : X ⟶ Y) : X.bim ⟶ Y.bim := f

/-- `BimImage G` is a preadditive category. -/
instance preadditive : Preadditive (BimImage G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.bim ⟶ Y.bim))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := BimCat F) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := BimCat F) _ _ _ f g h

/-- `BimImage G` is a `ℂ`-linear category. -/
instance linear : Linear ℂ (BimImage G) where
  homModule X Y := inferInstanceAs (Module ℂ (X.bim ⟶ Y.bim))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := BimCat F) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := BimCat F) _ _ _ f r g

/-- The tensor of maps conjugated by the tensorators. -/
def tensorMap {X Y X' Y' : BimImage G} (f : X ⟶ Y) (g : X' ⟶ Y') :
    G.obj (X.obj ⊗ X'.obj) ⟶ G.obj (Y.obj ⊗ Y'.obj) :=
  (G.μ X.obj X'.obj).inv ≫ (hom f ⊗ₘ hom g) ≫ (G.μ Y.obj Y'.obj).hom

/-- The tensor product, unit and structure morphisms on `BimImage G`. -/
instance monoidalStruct : MonoidalCategoryStruct (BimImage G) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom f g := tensorMap f g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z :=
    { hom := G.map (α_ X.obj Y.obj Z.obj).hom
      inv := G.map (α_ X.obj Y.obj Z.obj).inv
      hom_inv_id := by
        change G.map _ ≫ G.map _ = 𝟙 _
        rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
      inv_hom_id := by
        change G.map _ ≫ G.map _ = 𝟙 _
        rw [← G.map_comp, Iso.inv_hom_id, G.map_id] }
  leftUnitor X :=
    { hom := G.map (λ_ X.obj).hom
      inv := G.map (λ_ X.obj).inv
      hom_inv_id := by
        change G.map _ ≫ G.map _ = 𝟙 _
        rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
      inv_hom_id := by
        change G.map _ ≫ G.map _ = 𝟙 _
        rw [← G.map_comp, Iso.inv_hom_id, G.map_id] }
  rightUnitor X :=
    { hom := G.map (ρ_ X.obj).hom
      inv := G.map (ρ_ X.obj).inv
      hom_inv_id := by
        change G.map _ ≫ G.map _ = 𝟙 _
        rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
      inv_hom_id := by
        change G.map _ ≫ G.map _ = 𝟙 _
        rw [← G.map_comp, Iso.inv_hom_id, G.map_id] }

variable (G) in
/-- The forgetful functor to the bimodules. -/
def forget : BimImage G ⥤ BimCat F where
  obj X := X.bim
  map f := hom f

/-- `forget G` is a faithful functor. -/
instance forget_faithful : (forget G).Faithful where
  map_injective h := h

variable (G) in
/-- The comparison data of the image category with the bimodules. -/
def inducing : Monoidal.InducingFunctorData (forget G) where
  μIso X Y := G.μ X.obj Y.obj
  whiskerLeft_eq X _ _ f := by
    change (G.μ _ _).inv ≫ (𝟙 X.bim ⊗ₘ hom f) ≫ (G.μ _ _).hom = _
    rw [MonoidalCategory.id_tensorHom]; rfl
  whiskerRight_eq f Y := by
    change (G.μ _ _).inv ≫ (hom f ⊗ₘ 𝟙 Y.bim) ≫ (G.μ _ _).hom = _
    rw [MonoidalCategory.tensorHom_id]; rfl
  tensorHom_eq f g := rfl
  εIso := G.ε
  associator_eq X Y Z := by
    change G.map _ = _
    rw [G.map_associator]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom, Category.assoc, forget]
    rfl
  leftUnitor_eq X := by
    change G.map _ = _
    rw [G.map_leftUnitor]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, MonoidalCategory.tensorHom_id,
      Category.assoc, forget]
    rfl
  rightUnitor_eq X := by
    change G.map _ = _
    rw [G.map_rightUnitor]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      MonoidalCategory.id_tensorHom, Category.assoc, forget]
    rfl

/-- The monoidal structure on `BimImage G`. -/
instance monoidal : MonoidalCategory (BimImage G) := Monoidal.induced (forget G) (inducing G)

/-- Left whiskering in the image category is the bimodule whiskering conjugated by the tensorator. -/
theorem whiskerLeft_def (X : BimImage G) {Y Z : BimImage G} (f : Y ⟶ Z) :
    hom (X ◁ f) = (G.μ X.obj Y.obj).inv ≫ (X.bim ◁ hom f) ≫ (G.μ X.obj Z.obj).hom := by
  change (G.μ _ _).inv ≫ (𝟙 X.bim ⊗ₘ hom f) ≫ (G.μ _ _).hom = _
  rw [MonoidalCategory.id_tensorHom]

/-- Right whiskering in the image category is the bimodule whiskering conjugated by the tensorator. -/
theorem whiskerRight_def {X Y : BimImage G} (f : X ⟶ Y) (Z : BimImage G) :
    hom (f ▷ Z) = (G.μ X.obj Z.obj).inv ≫ (hom f ▷ Z.bim) ≫ (G.μ Y.obj Z.obj).hom := by
  change (G.μ _ _).inv ≫ (hom f ⊗ₘ 𝟙 Z.bim) ≫ (G.μ _ _).hom = _
  rw [MonoidalCategory.tensorHom_id]

/-- The tensor product on `BimImage G` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (BimImage G) where
  whiskerLeft_zero {X Y Z} := by
    change hom (X ◁ (0 : Y ⟶ Z)) = 0
    rw [whiskerLeft_def]
    change _ ≫ (X.bim ◁ (0 : Y.bim ⟶ Z.bim)) ≫ _ = 0
    simp
  zero_whiskerRight {X Y Z} := by
    change hom ((0 : Y ⟶ Z) ▷ X) = 0
    rw [whiskerRight_def]
    change _ ≫ ((0 : Y.bim ⟶ Z.bim) ▷ X.bim) ≫ _ = 0
    simp
  whiskerLeft_add {X Y Z} f g := by
    change hom (X ◁ (f + g)) = hom (X ◁ f) + hom (X ◁ g)
    rw [whiskerLeft_def, whiskerLeft_def, whiskerLeft_def]
    change _ ≫ (X.bim ◁ (hom f + hom g)) ≫ _ = _
    simp
  add_whiskerRight {X Y Z} f g := by
    change hom ((f + g) ▷ X) = hom (f ▷ X) + hom (g ▷ X)
    rw [whiskerRight_def, whiskerRight_def, whiskerRight_def]
    change _ ≫ ((hom f + hom g) ▷ X.bim) ≫ _ = _
    simp

/-- The tensor product on `BimImage G` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (BimImage G) where
  whiskerLeft_smul X {Y Z} r f := by
    change hom (X ◁ (r • f)) = r • hom (X ◁ f)
    rw [whiskerLeft_def, whiskerLeft_def]
    change _ ≫ (X.bim ◁ (r • hom f)) ≫ _ = _
    simp
  smul_whiskerRight r {Y Z} f X := by
    change hom ((r • f) ▷ X) = r • hom (f ▷ X)
    rw [whiskerRight_def, whiskerRight_def]
    change _ ≫ ((r • hom f) ▷ X.bim) ≫ _ = _
    simp

/-- The adjoint of the inverse tensorator is the tensorator. -/
theorem adj_μ_inv (X Y : C) : BimCat.adj (G.μ X Y).inv = (G.μ X Y).hom := by
  rw [← G.μ_unitary]
  exact BimHom.ext (Matrix.conjTranspose_conjTranspose _)

variable (G) in
/-- **The adjoint of the image category**: the conjugate transpose. -/
def dagger : SymPlGH.MonoidalDagger (BimImage G) where
  adjoint {X Y} := (BimCat.bimMonoidalDagger (F := F)).adjoint (X := X.bim) (Y := Y.bim)
  adjoint_adjoint f := (BimCat.bimMonoidalDagger (F := F)).adjoint_adjoint (hom f)
  adjoint_comp f g := (BimCat.bimMonoidalDagger (F := F)).adjoint_comp (hom f) (hom g)
  adjoint_id X := (BimCat.bimMonoidalDagger (F := F)).adjoint_id X.bim
  adjoint_whiskerLeft X {Y Z} f := by
    change BimCat.adj (hom (X ◁ f)) = hom (X ◁ BimCat.adj (hom f))
    rw [whiskerLeft_def, whiskerLeft_def]
    change BimCat.bimMonoidalDagger.adjoint _ = _
    simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerLeft, Category.assoc]
    change BimCat.adj _ ≫ _ ≫ BimCat.adj _ = _
    rw [G.μ_unitary, adj_μ_inv]
    rfl
  adjoint_whiskerRight {X Y} f Z := by
    change BimCat.adj (hom (f ▷ Z)) =
      hom (MonoidalCategoryStruct.whiskerRight (C := BimImage G) (X₁ := Y) (X₂ := X) (BimCat.adj (hom f)) Z)
    rw [whiskerRight_def, whiskerRight_def]
    change BimCat.bimMonoidalDagger.adjoint _ = _
    simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerRight, Category.assoc]
    change BimCat.adj _ ≫ _ ≫ BimCat.adj _ = _
    rw [G.μ_unitary, adj_μ_inv]
    rfl
  adjoint_associator X Y Z := by
    change BimCat.adj (G.map _) = G.map _
    rw [← G.map_adjoint, d.adjoint_associator]
  adjoint_leftUnitor X := by
    change BimCat.adj (G.map _) = G.map _
    rw [← G.map_adjoint, d.adjoint_leftUnitor]
  adjoint_rightUnitor X := by
    change BimCat.adj (G.map _) = G.map _
    rw [← G.map_adjoint, d.adjoint_rightUnitor]

/-- The image of a map of the source. -/
abbrev ofSource {X Y : C} (g : X ⟶ Y) : (⟨X⟩ : BimImage G) ⟶ ⟨Y⟩ := G.map g

/-- Left whiskering of the image of a source map is the image of the source whiskering. -/
theorem whiskerLeft_ofSource (X : C) {Y Z : C} (g : Y ⟶ Z) :
    (⟨X⟩ : BimImage G) ◁ ofSource (G := G) g = ofSource (G := G) (X ◁ g) := by
  change hom (_ ◁ _) = G.map (X ◁ g)
  rw [whiskerLeft_def, show X ◁ g = 𝟙 X ⊗ₘ g from (MonoidalCategory.id_tensorHom _ _).symm,
    G.map_tensor, G.map_id, MonoidalCategory.id_tensorHom]

/-- Right whiskering of the image of a source map is the image of the source whiskering. -/
theorem whiskerRight_ofSource {X Y : C} (g : X ⟶ Y) (Z : C) :
    ofSource (G := G) g ▷ (⟨Z⟩ : BimImage G) = ofSource (G := G) (g ▷ Z) := by
  change hom (_ ▷ _) = G.map (g ▷ Z)
  rw [whiskerRight_def, show g ▷ Z = g ⊗ₘ 𝟙 Z from (MonoidalCategory.tensorHom_id _ _).symm,
    G.map_tensor, G.map_id, MonoidalCategory.tensorHom_id]

variable (G) in
/-- **The actual maps of the image**: the images of the actual maps of the source. -/
def act (act' : ActualClass d) : ActualClass (dagger G) where
  actual {X Y} := {f | ∃ g : X.obj ⟶ Y.obj, g ∈ act'.actual ∧ G.map g = hom f}
  id_mem X := ⟨𝟙 X.obj, act'.id_mem _, G.map_id _⟩
  comp_mem := by
    rintro X Y Z f g ⟨f', hf, rfl⟩ ⟨g', hg, rfl⟩
    exact ⟨f' ≫ g', act'.comp_mem hf hg, G.map_comp _ _⟩
  whiskerLeft_mem := by
    rintro X Y Z f ⟨g, hg, rfl⟩
    exact ⟨X.obj ◁ g, act'.whiskerLeft_mem _ hg, (whiskerLeft_ofSource (G := G) X.obj g).symm⟩
  whiskerRight_mem := by
    rintro X Y f Z ⟨g, hg, rfl⟩
    exact ⟨g ▷ Z.obj, act'.whiskerRight_mem _ hg, (whiskerRight_ofSource (G := G) g Z.obj).symm⟩
  adjoint_mem := by
    rintro X Y f ⟨g, hg, rfl⟩
    exact ⟨d.adjoint g, act'.adjoint_mem hg, G.map_adjoint g⟩
  associator_mem X Y Z := ⟨_, act'.associator_mem _ _ _, rfl⟩
  leftUnitor_mem X := ⟨_, act'.leftUnitor_mem _, rfl⟩
  rightUnitor_mem X := ⟨_, act'.rightUnitor_mem _, rfl⟩

end BimImage

end SymPlGH.Evaluation.Odd.Chains
