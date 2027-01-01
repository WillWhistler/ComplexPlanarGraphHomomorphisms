module

public import SymPlGH.Decision.Spaces.Words.Basic
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import SymPlGH.Literature.CompactOpeningStructuralLabels

/-!
# The category of symmetric maps on words

Lemma 43.1: the symmetric maps `𝒮` form a
monoidal dagger category on the symmetric words. For a family of symmetric maps
`𝒮 : SymmetricSpaces D d` of a `ℂ`-linear monoidal dagger category `C`, the words with the maps of
`𝒮` between their readings form the category `SymCat 𝒮`: monoidal (tensor products of words, the
coherence maps of `C`), `ℂ`-linear, with the adjoint of `C` (`SymCat.dagger`). Faithful positive
functionals and finite dimension of the Hom spaces restrict from `C` (`SymCat.rowState`,
`SymCat.finiteDimensional`); the inclusion of maps is injective and linear (`SymCat.val`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

/-- **The symmetric words with the symmetric maps** of `𝒮`. -/
@[nolint unusedArguments]
def SymCat (_𝒮 : SymmetricSpaces D d) : Type := Word Λ

namespace SymCat

variable (𝒮 : SymmetricSpaces D d)

/-- The word of an object. -/
abbrev word (U : SymCat 𝒮) : Word Λ := U

/-- The object of a word. -/
abbrev ofWord (U : Word Λ) : SymCat 𝒮 := U

instance : Category.{v} (SymCat 𝒮) where
  Hom U W := 𝒮.S U W
  id U := ⟨𝟙 (real D U), 𝒮.id_mem U⟩
  comp f g := ⟨f.1 ≫ g.1, 𝒮.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable {𝒮}

/-- Two maps of the symmetric category with the same underlying map are equal. -/
theorem hom_ext {U W : SymCat 𝒮} {f g : U ⟶ W} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The underlying map of an identity is the identity of the realization. -/
@[simp] theorem id_val (U : SymCat 𝒮) : (𝟙 U : U ⟶ U).1 = 𝟙 (real D U) := rfl

/-- The underlying map of a composite is the composite of the underlying maps. -/
@[simp] theorem comp_val {U W X : SymCat 𝒮} (f : U ⟶ W) (g : W ⟶ X) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

variable (𝒮)

instance : MonoidalCategoryStruct (SymCat 𝒮) where
  tensorObj U W := (Word.tensor U W : Word Λ)
  whiskerLeft U _ _ f := ⟨real D U ◁ f.1, 𝒮.whiskerLeft_mem U f.2⟩
  whiskerRight f W := ⟨f.1 ▷ real D W, 𝒮.whiskerRight_mem f.2 W⟩
  tensorHom f g := ⟨f.1 ⊗ₘ g.1, 𝒮.tensor_mem f.2 g.2⟩
  tensorUnit := (Word.empty : Word Λ)
  associator U W X :=
    { hom := ⟨(α_ (real D U) (real D W) (real D X)).hom, 𝒮.assoc_mem U W X⟩
      inv := ⟨(α_ (real D U) (real D W) (real D X)).inv, 𝒮.assoc_inv_mem U W X⟩
      hom_inv_id := Subtype.ext (α_ (real D U) (real D W) (real D X)).hom_inv_id
      inv_hom_id := Subtype.ext (α_ (real D U) (real D W) (real D X)).inv_hom_id }
  leftUnitor U :=
    { hom := ⟨(λ_ (real D U)).hom, 𝒮.leftUnitor_mem U⟩
      inv := ⟨(λ_ (real D U)).inv, 𝒮.leftUnitor_inv_mem U⟩
      hom_inv_id := Subtype.ext (λ_ (real D U)).hom_inv_id
      inv_hom_id := Subtype.ext (λ_ (real D U)).inv_hom_id }
  rightUnitor U :=
    { hom := ⟨(ρ_ (real D U)).hom, 𝒮.rightUnitor_mem U⟩
      inv := ⟨(ρ_ (real D U)).inv, 𝒮.rightUnitor_inv_mem U⟩
      hom_inv_id := Subtype.ext (ρ_ (real D U)).hom_inv_id
      inv_hom_id := Subtype.ext (ρ_ (real D U)).inv_hom_id }

instance : MonoidalCategory (SymCat 𝒮) where
  tensorHom_def f g := Subtype.ext (MonoidalCategory.tensorHom_def (C := C) f.1 g.1)
  id_tensorHom_id U W := Subtype.ext (MonoidalCategory.id_tensorHom_id (C := C) (real D U) (real D W))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Subtype.ext (MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id U W := Subtype.ext (MonoidalCategory.whiskerLeft_id (C := C) (real D U) (real D W))
  id_whiskerRight U W := Subtype.ext (MonoidalCategory.id_whiskerRight (C := C) (real D U) (real D W))
  associator_naturality f₁ f₂ f₃ :=
    Subtype.ext (MonoidalCategory.associator_naturality (C := C) f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := Subtype.ext (MonoidalCategory.leftUnitor_naturality (C := C) f.1)
  rightUnitor_naturality f := Subtype.ext (MonoidalCategory.rightUnitor_naturality (C := C) f.1)
  pentagon U W X Y :=
    Subtype.ext (MonoidalCategory.pentagon (C := C) (real D U) (real D W) (real D X) (real D Y))
  triangle U W := Subtype.ext (MonoidalCategory.triangle (C := C) (real D U) (real D W))

instance : Preadditive (SymCat 𝒮) where
  homGroup U W := inferInstanceAs (AddCommGroup (𝒮.S U W))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp (C := C) _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add (C := C) _ _ _ f.1 g.1 h.1)

instance : Linear ℂ (SymCat 𝒮) where
  homModule U W := inferInstanceAs (Module ℂ (𝒮.S U W))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp (C := C) _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul (C := C) _ _ _ f.1 r g.1)

instance : MonoidalPreadditive (SymCat 𝒮) where
  whiskerLeft_zero := Subtype.ext (MonoidalPreadditive.whiskerLeft_zero (C := C))
  zero_whiskerRight := Subtype.ext (MonoidalPreadditive.zero_whiskerRight (C := C))
  whiskerLeft_add f g := Subtype.ext (MonoidalPreadditive.whiskerLeft_add (C := C) f.1 g.1)
  add_whiskerRight f g := Subtype.ext (MonoidalPreadditive.add_whiskerRight (C := C) f.1 g.1)

instance : MonoidalLinear ℂ (SymCat 𝒮) where
  whiskerLeft_smul U _ _ r f := Subtype.ext (MonoidalLinear.whiskerLeft_smul (C := C) (real D U) r f.1)
  smul_whiskerRight r _ _ f W := Subtype.ext (MonoidalLinear.smul_whiskerRight (C := C) r f.1 (real D W))

variable {𝒮}

/-- The underlying map of a left whiskering is the left whiskering of the underlying map. -/
@[simp] theorem whiskerLeft_val (U : SymCat 𝒮) {W X : SymCat 𝒮} (f : W ⟶ X) :
    (U ◁ f).1 = real D U ◁ f.1 := rfl
/-- The underlying map of a right whiskering is the right whiskering of the underlying map. -/
@[simp] theorem whiskerRight_val {U W : SymCat 𝒮} (f : U ⟶ W) (X : SymCat 𝒮) :
    (f ▷ X).1 = f.1 ▷ real D X := rfl
/-- The underlying map of a tensor of maps is the tensor of the underlying maps. -/
@[simp] theorem tensorHom_val {U W X Y : SymCat 𝒮} (f : U ⟶ W) (g : X ⟶ Y) :
    (f ⊗ₘ g).1 = f.1 ⊗ₘ g.1 := rfl
/-- The underlying map of the associator is the associator of the realizations. -/
@[simp] theorem associator_hom_val (U W X : SymCat 𝒮) :
    (α_ U W X).hom.1 = (α_ (real D U) (real D W) (real D X)).hom := rfl
/-- The underlying map of the inverse associator is the inverse associator of the realizations. -/
@[simp] theorem associator_inv_val (U W X : SymCat 𝒮) :
    (α_ U W X).inv.1 = (α_ (real D U) (real D W) (real D X)).inv := rfl
/-- The underlying map of the left unitor is the left unitor of the realization. -/
@[simp] theorem leftUnitor_hom_val (U : SymCat 𝒮) : (λ_ U).hom.1 = (λ_ (real D U)).hom := rfl
/-- The underlying map of the inverse left unitor is the inverse left unitor of the realization. -/
@[simp] theorem leftUnitor_inv_val (U : SymCat 𝒮) : (λ_ U).inv.1 = (λ_ (real D U)).inv := rfl
/-- The underlying map of the right unitor is the right unitor of the realization. -/
@[simp] theorem rightUnitor_hom_val (U : SymCat 𝒮) : (ρ_ U).hom.1 = (ρ_ (real D U)).hom := rfl
/-- The underlying map of the inverse right unitor is the inverse right unitor of the realization. -/
@[simp] theorem rightUnitor_inv_val (U : SymCat 𝒮) : (ρ_ U).inv.1 = (ρ_ (real D U)).inv := rfl
/-- The underlying map of a sum is the sum of the underlying maps. -/
@[simp] theorem add_val {U W : SymCat 𝒮} (f g : U ⟶ W) : (f + g).1 = f.1 + g.1 := rfl
/-- The underlying map of a scalar multiple is the scalar multiple of the underlying map. -/
@[simp] theorem smul_val {U W : SymCat 𝒮} (c : ℂ) (f : U ⟶ W) : (c • f).1 = c • f.1 := rfl
/-- The underlying map of zero is zero. -/
@[simp] theorem zero_val {U W : SymCat 𝒮} : (0 : U ⟶ W).1 = 0 := rfl
/-- The underlying matrix of a finite sum of symmetric maps is the sum of the matrices. -/
@[simp] theorem sum_val {U W : SymCat 𝒮} {ι : Type*} (t : Finset ι) (f : ι → (U ⟶ W)) :
    (∑ i ∈ t, f i).1 = ∑ i ∈ t, (f i).1 :=
  map_sum (𝒮.S U W).subtype f t

variable (𝒮)

/-- The underlying map of a symmetric map, as a linear map. -/
def val (U W : SymCat 𝒮) : (U ⟶ W) →ₗ[ℂ] (real D (U : Word Λ) ⟶ real D (W : Word Λ)) :=
  (𝒮.S U W).subtype

/-- Taking the underlying map is injective. -/
theorem val_injective (U W : SymCat 𝒮) : Function.Injective (val 𝒮 U W) := Subtype.val_injective

/-- **The adjoint of `C` on the symmetric maps.** -/
def dagger : MonoidalDagger (SymCat 𝒮) where
  adjoint :=
    { toFun := fun f => ⟨d.adjoint f.1, 𝒮.adjoint_mem f.2⟩
      map_add' := fun f g => Subtype.ext (map_add d.adjoint f.1 g.1)
      map_smul' := fun c f => Subtype.ext (map_smulₛₗ d.adjoint c f.1) }
  adjoint_adjoint f := Subtype.ext (d.adjoint_adjoint f.1)
  adjoint_comp f g := Subtype.ext (d.adjoint_comp f.1 g.1)
  adjoint_id U := Subtype.ext (d.adjoint_id (real D U))
  adjoint_whiskerLeft U _ _ f := Subtype.ext (d.adjoint_whiskerLeft (real D U) f.1)
  adjoint_whiskerRight f W := Subtype.ext (d.adjoint_whiskerRight f.1 (real D W))
  adjoint_associator U W X := Subtype.ext (d.adjoint_associator (real D U) (real D W) (real D X))
  adjoint_leftUnitor U := Subtype.ext (d.adjoint_leftUnitor (real D U))
  adjoint_rightUnitor U := Subtype.ext (d.adjoint_rightUnitor (real D U))

variable {𝒮} in
/-- The underlying map of an adjoint is the adjoint of the underlying map. -/
@[simp] theorem adjoint_val {U W : SymCat 𝒮} (f : U ⟶ W) : ((dagger 𝒮).adjoint f).1 = d.adjoint f.1 :=
  rfl

/-- **Faithful positive functionals** of the symmetric maps, restricted from `C`. -/
def rowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (U : SymCat 𝒮) :
    (dagger 𝒮).toComplexDagger.RowState U where
  functional := (rows (real D U)).functional ∘ₗ val 𝒮 U U
  hermitian a := (rows (real D U)).hermitian a.1
  positive W f := (rows (real D U)).positive (real D W) f.1
  faithful W f hf := Subtype.ext ((rows (real D U)).faithful (real D W) f.1 hf)

/-- When all hom spaces of the ambient category are finite-dimensional, so are those of the
    symmetric category. -/
theorem finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (U W : SymCat 𝒮) :
    FiniteDimensional ℂ (U ⟶ W) :=
  haveI := fin (real D U) (real D W)
  inferInstanceAs (FiniteDimensional ℂ (𝒮.S U W))

end SymCat

end SymPlGH.Decision.Spaces.Words
