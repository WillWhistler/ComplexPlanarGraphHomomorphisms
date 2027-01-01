module

public import SymPlGH.Decision.Spaces.Fibres.Statement
public import SymPlGH.Decision.Spaces.Fibres.SwapSymmetry
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# All maps on symmetric words form a symmetric category

Lemma 43.6: on their words all `𝒞`-maps are taken, and this is still symmetric: for each letter the
half-braiding is natural at every such map in the other variable, and on these words its inverse is the
opposite passage by symmetry, giving naturality in both variables.

The symmetric letters `D a` of a `ℂ`-linear monoidal dagger category `C` carry unitary
half-braidings `hb a Y : D a ⊗ Y → Y ⊗ D a`, natural in `Y`, compatible with tensor
products and the unit, and symmetric on pairs of letters (`CentralLetters`). The words
in these letters with all maps of `C` between their readings form the category
`SymWords D`, monoidal, linear and with the adjoint of `C`. The crossing of two words
cables the half-braidings of the letters of the first word (`crossing`); it is natural
in the second variable for all maps of `C`, satisfies the hexagons, is involutive and
unitary, hence `SymWords D` is symmetric (`symWordsSymmetric`). Faithful positive
functionals, finite dimension and a scalar-simple unit pass from `C`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Sharp

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A cabled crossing of tensors satisfies the hexagon step. -/
theorem hexagon_cable_step {X₁ X₂ Y₁ Y₂ : C} (c21 : X₂ ⊗ Y₁ ⟶ Y₁ ⊗ X₂) (c22 : X₂ ⊗ Y₂ ⟶ Y₂ ⊗ X₂)
    (c11 : X₁ ⊗ Y₁ ⟶ Y₁ ⊗ X₁) (c12 : X₁ ⊗ Y₂ ⟶ Y₂ ⊗ X₁) :
    (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫ X₁ ◁ ((α_ X₂ Y₁ Y₂).inv ≫ c21 ▷ Y₂ ≫ (α_ Y₁ X₂ Y₂).hom ≫
      Y₁ ◁ c22 ≫ (α_ Y₁ Y₂ X₂).inv) ≫ (α_ X₁ (Y₁ ⊗ Y₂) X₂).inv ≫
      ((α_ X₁ Y₁ Y₂).inv ≫ c11 ▷ Y₂ ≫ (α_ Y₁ X₁ Y₂).hom ≫ Y₁ ◁ c12 ≫ (α_ Y₁ Y₂ X₁).inv) ▷ X₂ ≫
      (α_ (Y₁ ⊗ Y₂) X₁ X₂).hom =
    (α_ (X₁ ⊗ X₂) Y₁ Y₂).inv ≫ ((α_ X₁ X₂ Y₁).hom ≫ X₁ ◁ c21 ≫ (α_ X₁ Y₁ X₂).inv ≫
      c11 ▷ X₂ ≫ (α_ Y₁ X₁ X₂).hom) ▷ Y₂ ≫ (α_ Y₁ (X₁ ⊗ X₂) Y₂).hom ≫
      Y₁ ◁ ((α_ X₁ X₂ Y₂).hom ≫ X₁ ◁ c22 ≫ (α_ X₁ Y₂ X₂).inv ≫ c12 ▷ X₂ ≫ (α_ Y₂ X₁ X₂).hom) ≫
      (α_ Y₁ Y₂ (X₁ ⊗ X₂)).inv := by
  calc _ = 𝟙 _ ⊗≫ X₁ ◁ c21 ▷ Y₂ ⊗≫ ((X₁ ⊗ Y₁) ◁ c22 ≫ c11 ▷ (Y₂ ⊗ X₂)) ⊗≫
        Y₁ ◁ c12 ▷ X₂ ⊗≫ 𝟙 ((Y₁ ⊗ Y₂) ⊗ (X₁ ⊗ X₂)) := by monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ c21 ▷ Y₂ ⊗≫ (c11 ▷ (X₂ ⊗ Y₂) ≫ (Y₁ ⊗ X₁) ◁ c22) ⊗≫
        Y₁ ◁ c12 ▷ X₂ ⊗≫ 𝟙 ((Y₁ ⊗ Y₂) ⊗ (X₁ ⊗ X₂)) := by rw [whisker_exchange]
    _ = _ := by monoidal

end Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

variable (D d) in
/-- **Central symmetric letters** (Lemma 43.6): unitary half-braidings natural in the
second variable, compatible with tensor products and the unit, symmetric on letters. -/
structure CentralLetters where
  hb : ∀ (a : Λ) (Y : C), D a ⊗ Y ⟶ Y ⊗ D a
  natural : ∀ (a : Λ) {Y Y' : C} (f : Y ⟶ Y'), D a ◁ f ≫ hb a Y' = hb a Y ≫ f ▷ D a
  tensor : ∀ (a : Λ) (Y Y' : C), hb a (Y ⊗ Y') =
    (α_ _ _ _).inv ≫ hb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ hb a Y' ≫ (α_ _ _ _).inv
  unit : ∀ a : Λ, hb a (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  unitary : ∀ (a : Λ) (Y : C), d.adjoint (hb a Y) ≫ hb a Y = 𝟙 _
  unitary' : ∀ (a : Λ) (Y : C), hb a Y ≫ d.adjoint (hb a Y) = 𝟙 _
  symm : ∀ a b : Λ, hb a (D b) ≫ hb b (D a) = 𝟙 _

namespace CentralLetters

variable (Z : CentralLetters D d)

/-- The passage of a symmetric word through an object, cabling the half-braidings. -/
def crossing : (U : Word Λ) → (Y : C) → (real D U ⊗ Y ⟶ Y ⊗ real D U)
  | .empty, Y => (λ_ Y).hom ≫ (ρ_ Y).inv
  | .letter a, Y => Z.hb a Y
  | .tensor U₁ U₂, Y => (α_ _ _ _).hom ≫ real D U₁ ◁ crossing U₂ Y ≫ (α_ _ _ _).inv ≫
      crossing U₁ Y ▷ real D U₂ ≫ (α_ _ _ _).hom

/-- The crossing of a symmetric word is natural in the other object. -/
theorem crossing_natural : ∀ (U : Word Λ) {Y Y' : C} (f : Y ⟶ Y'),
    real D U ◁ f ≫ Z.crossing U Y' = Z.crossing U Y ≫ f ▷ real D U
  | .empty, _, _, f => cable_unit_natural f
  | .letter a, _, _, f => Z.natural a f
  | .tensor U₁ U₂, _, _, f =>
    cable_natural f _ _ _ _ (crossing_natural U₁ f) (crossing_natural U₂ f)

/-- The crossing of a symmetric word past a tensor is the composite of the crossings past the
    factors. -/
theorem crossing_tensor : ∀ (U : Word Λ) (Y Y' : C),
    Z.crossing U (Y ⊗ Y') = (α_ _ _ _).inv ≫ Z.crossing U Y ▷ Y' ≫ (α_ _ _ _).hom ≫
      Y ◁ Z.crossing U Y' ≫ (α_ _ _ _).inv
  | .empty, Y, Y' => by simp only [crossing]; monoidal
  | .letter a, Y, Y' => Z.tensor a Y Y'
  | .tensor U₁ U₂, Y, Y' => by
    simp only [crossing]
    rw [crossing_tensor U₁, crossing_tensor U₂]
    exact hexagon_cable_step _ _ _ _

/-- The crossing past the unit is the composite of the unitors. -/
theorem crossing_unit : ∀ U : Word Λ, Z.crossing U (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  | .empty => by simp only [crossing]; monoidal
  | .letter a => Z.unit a
  | .tensor U₁ U₂ => by
    simp only [crossing]
    rw [crossing_unit U₁, crossing_unit U₂]
    monoidal

/-- The half-braiding of a letter followed by the crossing back is the identity. -/
theorem hb_crossing (a : Λ) : ∀ W : Word Λ, Z.hb a (real D W) ≫ Z.crossing W (D a) = 𝟙 _
  | .empty => by
    change Z.hb a (𝟙_ C) ≫ _ = _
    rw [Z.unit]; simp only [crossing]; monoidal
  | .letter b => Z.symm a b
  | .tensor W₁ W₂ => by
    change Z.hb a (real D W₁ ⊗ real D W₂) ≫ _ = _
    rw [Z.tensor]
    exact cancel_pass _ _ _ _ (hb_crossing a W₁) (hb_crossing a W₂)

/-- Crossing two words twice is the identity. -/
theorem crossing_crossing : ∀ U W : Word Λ,
    Z.crossing U (real D W) ≫ Z.crossing W (real D U) = 𝟙 _
  | .empty, W => by
    change _ ≫ Z.crossing W (𝟙_ C) = _
    rw [Z.crossing_unit]; simp only [crossing]; monoidal
  | .letter a, W => Z.hb_crossing a W
  | .tensor U₁ U₂, W => by
    change _ ≫ Z.crossing W (real D U₁ ⊗ real D U₂) = _
    rw [Z.crossing_tensor]
    exact cancel_cab _ _ _ _ (crossing_crossing U₁ W) (crossing_crossing U₂ W)

/-- The crossing is a coisometry: its adjoint followed by the crossing is the identity. -/
theorem adjoint_crossing_comp : ∀ (U : Word Λ) (Y : C),
    d.adjoint (Z.crossing U Y) ≫ Z.crossing U Y = 𝟙 _
  | .empty, Y => by
    change d.adjoint ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (λ_ Y).hom ≫ (ρ_ Y).inv = _
    rw [adjoint_unitors' d]; monoidal
  | .letter a, Y => Z.unitary a Y
  | .tensor U₁ U₂, Y => by
    change d.adjoint ((α_ _ _ _).hom ≫ real D U₁ ◁ Z.crossing U₂ Y ≫ (α_ _ _ _).inv ≫
      Z.crossing U₁ Y ▷ real D U₂ ≫ (α_ _ _ _).hom) ≫ _ = _
    rw [adjoint_cabStep]
    exact cancel_pass _ _ _ _ (adjoint_crossing_comp U₁ Y) (adjoint_crossing_comp U₂ Y)

/-- The crossing past a symmetric word is natural in the crossing word. -/
theorem crossing_natural_left {U U' : Word Λ} (f : real D U ⟶ real D U') (W : Word Λ) :
    f ▷ real D W ≫ Z.crossing U' (real D W) = Z.crossing U (real D W) ≫ real D W ◁ f := by
  have n := Z.crossing_natural W f
  calc f ▷ real D W ≫ Z.crossing U' (real D W)
      = Z.crossing U (real D W) ≫ (Z.crossing W (real D U) ≫ f ▷ real D W) ≫
          Z.crossing U' (real D W) := by
        simp only [← Category.assoc]; rw [Z.crossing_crossing, Category.id_comp]
    _ = Z.crossing U (real D W) ≫ real D W ◁ f := by
        rw [← n]; simp only [Category.assoc, Z.crossing_crossing, Category.comp_id]

/-- The crossings satisfy the forward hexagon identity. -/
theorem crossing_hexagon_forward (U W X : Word Λ) :
    (α_ (real D U) (real D W) (real D X)).hom ≫ Z.crossing U (real D W ⊗ real D X) ≫
      (α_ (real D W) (real D X) (real D U)).hom =
    Z.crossing U (real D W) ▷ real D X ≫ (α_ (real D W) (real D U) (real D X)).hom ≫
      real D W ◁ Z.crossing U (real D X) := by
  rw [Z.crossing_tensor]
  exact hexagon_of_cable _ _

/-- The crossings satisfy the reverse hexagon identity. -/
theorem crossing_hexagon_reverse (U W X : Word Λ) :
    (α_ (real D U) (real D W) (real D X)).inv ≫ Z.crossing (.tensor U W) (real D X) ≫
      (α_ (real D X) (real D U) (real D W)).inv =
    real D U ◁ Z.crossing W (real D X) ≫ (α_ (real D U) (real D X) (real D W)).inv ≫
      Z.crossing U (real D X) ▷ real D W :=
  hexagon_of_cable' _ _

/-- The adjoint of the crossing of `U` past `W` is the crossing of `W` past `U`. -/
theorem adjoint_crossing (U W : Word Λ) :
    d.adjoint (Z.crossing U (real D W)) = Z.crossing W (real D U) := by
  calc d.adjoint (Z.crossing U (real D W))
      = d.adjoint (Z.crossing U (real D W)) ≫ Z.crossing U (real D W) ≫
          Z.crossing W (real D U) := by rw [Z.crossing_crossing, Category.comp_id]
    _ = Z.crossing W (real D U) := by
        rw [← Category.assoc, Z.adjoint_crossing_comp, Category.id_comp]

end CentralLetters

/-- **The symmetric words with all maps** between their readings. -/
@[nolint unusedArguments]
def SymWords (_D : Λ → C) : Type := Word Λ

instance : Category.{v} (SymWords D) where
  Hom U W := real D U ⟶ real D W
  id U := 𝟙 (real D U)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

instance : MonoidalCategoryStruct (SymWords D) where
  tensorObj U W := (Word.tensor U W : Word Λ)
  whiskerLeft U _ _ f := MonoidalCategoryStruct.whiskerLeft (C := C) (real D U) f
  whiskerRight f W := MonoidalCategoryStruct.whiskerRight (C := C) f (real D W)
  tensorHom f g := MonoidalCategoryStruct.tensorHom (C := C) f g
  tensorUnit := (Word.empty : Word Λ)
  associator U W X :=
    { hom := (α_ (real D U) (real D W) (real D X)).hom
      inv := (α_ (real D U) (real D W) (real D X)).inv
      hom_inv_id := (α_ (real D U) (real D W) (real D X)).hom_inv_id
      inv_hom_id := (α_ (real D U) (real D W) (real D X)).inv_hom_id }
  leftUnitor U :=
    { hom := (λ_ (real D U)).hom
      inv := (λ_ (real D U)).inv
      hom_inv_id := (λ_ (real D U)).hom_inv_id
      inv_hom_id := (λ_ (real D U)).inv_hom_id }
  rightUnitor U :=
    { hom := (ρ_ (real D U)).hom
      inv := (ρ_ (real D U)).inv
      hom_inv_id := (ρ_ (real D U)).hom_inv_id
      inv_hom_id := (ρ_ (real D U)).inv_hom_id }

instance : MonoidalCategory (SymWords D) where
  tensorHom_def f g := by exact MonoidalCategory.tensorHom_def (C := C) f g
  id_tensorHom_id U W := by exact MonoidalCategory.id_tensorHom_id (C := C) (real D U) (real D W)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by exact MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id U W := by exact MonoidalCategory.whiskerLeft_id (C := C) (real D U) (real D W)
  id_whiskerRight U W := by exact MonoidalCategory.id_whiskerRight (C := C) (real D U) (real D W)
  associator_naturality f₁ f₂ f₃ := by exact MonoidalCategory.associator_naturality (C := C) f₁ f₂ f₃
  leftUnitor_naturality f := by exact MonoidalCategory.leftUnitor_naturality (C := C) f
  rightUnitor_naturality f := by exact MonoidalCategory.rightUnitor_naturality (C := C) f
  pentagon U W X Y := by exact MonoidalCategory.pentagon (C := C) (real D U) (real D W) (real D X) (real D Y)
  triangle U W := by exact MonoidalCategory.triangle (C := C) (real D U) (real D W)

instance : Preadditive (SymWords D) where
  homGroup U W := inferInstanceAs (AddCommGroup (real D U ⟶ real D W))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := C) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := C) _ _ _ f g h

instance : Linear ℂ (SymWords D) where
  homModule U W := inferInstanceAs (Module ℂ (real D U ⟶ real D W))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := C) _ _ _ f r g

instance : MonoidalPreadditive (SymWords D) where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add f g := MonoidalPreadditive.whiskerLeft_add (C := C) f g
  add_whiskerRight f g := MonoidalPreadditive.add_whiskerRight (C := C) f g

instance : MonoidalLinear ℂ (SymWords D) where
  whiskerLeft_smul U _ _ r f := MonoidalLinear.whiskerLeft_smul (C := C) (real D U) r f
  smul_whiskerRight r _ _ f W := MonoidalLinear.smul_whiskerRight (C := C) r f (real D W)

variable (D d) in
/-- The adjoint of `C` on the symmetric words. -/
def symWordsDagger : MonoidalDagger (SymWords D) where
  adjoint := d.adjoint
  adjoint_adjoint f := d.adjoint_adjoint f
  adjoint_comp f g := d.adjoint_comp f g
  adjoint_id U := d.adjoint_id (real D U)
  adjoint_whiskerLeft U _ _ f := d.adjoint_whiskerLeft (real D U) f
  adjoint_whiskerRight f W := d.adjoint_whiskerRight f (real D W)
  adjoint_associator U W X := d.adjoint_associator (real D U) (real D W) (real D X)
  adjoint_leftUnitor U := d.adjoint_leftUnitor (real D U)
  adjoint_rightUnitor U := d.adjoint_rightUnitor (real D U)

/-- **The symmetry of the symmetric words** (Lemma 43.6) by the cabled half-braidings. -/
@[instance_reducible]
def symWordsSymmetric (Z : CentralLetters D d) : SymmetricCategory (SymWords D) where
  braiding U W :=
    { hom := Z.crossing U (real D W)
      inv := Z.crossing W (real D U)
      hom_inv_id := Z.crossing_crossing U W
      inv_hom_id := Z.crossing_crossing W U }
  braiding_naturality_right U _ _ f := Z.crossing_natural U f
  braiding_naturality_left {U U'} f W := by exact Z.crossing_natural_left (U := U) (U' := U') f W
  hexagon_forward U W X := by exact Z.crossing_hexagon_forward U W X
  hexagon_reverse U W X := by exact Z.crossing_hexagon_reverse U W X
  symmetry U W := Z.crossing_crossing U W

/-- The braiding of symmetric words is unitary. -/
theorem symWords_braiding_unitary (Z : CentralLetters D d) (U W : SymWords D) :
    letI := symWordsSymmetric Z
    (symWordsDagger D d).adjoint (β_ U W).hom = (β_ U W).inv := by
  exact Z.adjoint_crossing U W

/-- Faithful positive functionals on the symmetric words, from those of `C`. -/
def symWordsRowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (U : SymWords D) :
    (symWordsDagger D d).toComplexDagger.RowState U where
  functional := (rows (real D U)).functional
  hermitian a := (rows (real D U)).hermitian a
  positive W f := (rows (real D U)).positive (real D W) f
  faithful W f hf := (rows (real D U)).faithful (real D W) f hf

/-- When the hom spaces of the ambient category are finite-dimensional, so are those of the
    symmetric words. -/
theorem symWords_finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (U W : SymWords D) : FiniteDimensional ℂ (U ⟶ W) :=
  fin (real D U) (real D W)

/-- If the unit of the ambient category is scalar-simple, so is the unit of the symmetric words. -/
theorem symWords_unit_scalarSimple (h : ScalarSimple (𝟙_ C)) : ScalarSimple (𝟙_ (SymWords D)) where
  id_ne_zero := h.id_ne_zero
  scalar f := h.scalar f

end SymPlGH.Decision.Spaces.Sharp
