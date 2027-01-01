module

public import SymPlGH.Evaluation.Symmetric.Passage
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The symmetry of generated maps from supplied letter swaps

Lemma 43.1: the letters `D, D̄` and unitary swaps on ordered letter pairs, with the checks of involutivity,
the three-letter braid equations and the sliding of each letter through each tensor, cup and cap by the swaps,
give a symmetric dagger category `𝒮` of generated maps: sliding through swaps is the braid equation, and
sliding through composites and products follows by successive slides. The swaps need not be numerical flips.

The swaps `sw a b : a b → b a` are generated maps of an alphabet `F`. The passage of a
letter `a` through a word `Y` (`pass`) cables the swaps through the letters of `Y`; the
crossing of two words (`cab`) cables these passages through the letters of the first
word. `SwapChecks` asks that the swaps be unitary and involutive and that each letter
slide through each generator of `F` by its passage; when the swaps are among the
generators this includes the braid equations. Then:

* the crossing of words satisfies both hexagons (`cab_tensor_right` and the definition)
  and is involutive (`cab_cab`) and unitary (`adjoint_cab`);
* every letter slides through every generated map (`pass_natural`), hence the crossings
  are natural in both variables (`cab_natural_right`, `cab_natural_left`);

so the crossings form a `Passage` of the generated maps (`swapPassage`) and `Obj F` is
symmetric (`swapSymmetric`), with the supplied swaps as the symmetry on letters
(`swapSymmetric_braiding_letter`). Slides through adjoints of generators are not
checked: they follow from unitarity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A letter slides through a product of maps it slides through. -/
theorem slide_tensor {A Y Y' Z Z' : C} (f : Y ⟶ Y') (g : Z ⟶ Z') (p : A ⊗ Y ⟶ Y ⊗ A)
    (p' : A ⊗ Y' ⟶ Y' ⊗ A) (q : A ⊗ Z ⟶ Z ⊗ A) (q' : A ⊗ Z' ⟶ Z' ⊗ A)
    (hf : A ◁ f ≫ p' = p ≫ f ▷ A) (hg : A ◁ g ≫ q' = q ≫ g ▷ A) :
    A ◁ (f ⊗ₘ g) ≫ ((α_ A Y' Z').inv ≫ p' ▷ Z' ≫ (α_ Y' A Z').hom ≫ Y' ◁ q' ≫ (α_ Y' Z' A).inv) =
      ((α_ A Y Z).inv ≫ p ▷ Z ≫ (α_ Y A Z).hom ≫ Y ◁ q ≫ (α_ Y Z A).inv) ≫ (f ⊗ₘ g) ▷ A := by
  calc A ◁ (f ⊗ₘ g) ≫ ((α_ A Y' Z').inv ≫ p' ▷ Z' ≫ (α_ Y' A Z').hom ≫ Y' ◁ q' ≫ (α_ Y' Z' A).inv)
      = (α_ A Y Z).inv ≫ (A ◁ f) ▷ Z ≫ ((A ⊗ Y') ◁ g ≫ p' ▷ Z') ≫ (α_ Y' A Z').hom ≫
          Y' ◁ q' ≫ (α_ Y' Z' A).inv := by
        rw [tensorHom_def]; monoidal
    _ = (α_ A Y Z).inv ≫ (A ◁ f ≫ p') ▷ Z ≫ (α_ Y' A Z).hom ≫ Y' ◁ (A ◁ g ≫ q') ≫
          (α_ Y' Z' A).inv := by
        rw [whisker_exchange]; monoidal
    _ = (α_ A Y Z).inv ≫ p ▷ Z ≫ (α_ Y A Z).hom ≫ (f ▷ (A ⊗ Z) ≫ Y' ◁ q) ≫
          Y' ◁ (g ▷ A) ≫ (α_ Y' Z' A).inv := by
        rw [hf, hg]; monoidal
    _ = ((α_ A Y Z).inv ≫ p ▷ Z ≫ (α_ Y A Z).hom ≫ Y ◁ q ≫ (α_ Y Z A).inv) ≫ (f ⊗ₘ g) ▷ A := by
        rw [← whisker_exchange, tensorHom_def]; monoidal

/-- A crossing cabled from crossings natural in the second variable is natural. -/
theorem cable_natural {X₁ X₂ Y Y' : C} (f : Y ⟶ Y') (c₁ : X₁ ⊗ Y ⟶ Y ⊗ X₁)
    (c₁' : X₁ ⊗ Y' ⟶ Y' ⊗ X₁) (c₂ : X₂ ⊗ Y ⟶ Y ⊗ X₂) (c₂' : X₂ ⊗ Y' ⟶ Y' ⊗ X₂)
    (h₁ : X₁ ◁ f ≫ c₁' = c₁ ≫ f ▷ X₁) (h₂ : X₂ ◁ f ≫ c₂' = c₂ ≫ f ▷ X₂) :
    (X₁ ⊗ X₂) ◁ f ≫ ((α_ X₁ X₂ Y').hom ≫ X₁ ◁ c₂' ≫ (α_ X₁ Y' X₂).inv ≫ c₁' ▷ X₂ ≫
        (α_ Y' X₁ X₂).hom) =
      ((α_ X₁ X₂ Y).hom ≫ X₁ ◁ c₂ ≫ (α_ X₁ Y X₂).inv ≫ c₁ ▷ X₂ ≫ (α_ Y X₁ X₂).hom) ≫
        f ▷ (X₁ ⊗ X₂) := by
  calc (X₁ ⊗ X₂) ◁ f ≫ ((α_ X₁ X₂ Y').hom ≫ X₁ ◁ c₂' ≫ (α_ X₁ Y' X₂).inv ≫ c₁' ▷ X₂ ≫
        (α_ Y' X₁ X₂).hom)
      = (α_ X₁ X₂ Y).hom ≫ X₁ ◁ (X₂ ◁ f ≫ c₂') ≫ (α_ X₁ Y' X₂).inv ≫ c₁' ▷ X₂ ≫
          (α_ Y' X₁ X₂).hom := by monoidal
    _ = (α_ X₁ X₂ Y).hom ≫ X₁ ◁ c₂ ≫ (α_ X₁ Y X₂).inv ≫ (X₁ ◁ f ≫ c₁') ▷ X₂ ≫
          (α_ Y' X₁ X₂).hom := by rw [h₂]; monoidal
    _ = _ := by rw [h₁]; monoidal

/-- Two passages each cancelled by a crossing give a passage of the tensor cancelled by the tensor
    crossing. -/
theorem cancel_pass {A Y₁ Y₂ : C} (p₁ : A ⊗ Y₁ ⟶ Y₁ ⊗ A) (c₁ : Y₁ ⊗ A ⟶ A ⊗ Y₁)
    (p₂ : A ⊗ Y₂ ⟶ Y₂ ⊗ A) (c₂ : Y₂ ⊗ A ⟶ A ⊗ Y₂) (h₁ : p₁ ≫ c₁ = 𝟙 _) (h₂ : p₂ ≫ c₂ = 𝟙 _) :
    ((α_ A Y₁ Y₂).inv ≫ p₁ ▷ Y₂ ≫ (α_ Y₁ A Y₂).hom ≫ Y₁ ◁ p₂ ≫ (α_ Y₁ Y₂ A).inv) ≫
      ((α_ Y₁ Y₂ A).hom ≫ Y₁ ◁ c₂ ≫ (α_ Y₁ A Y₂).inv ≫ c₁ ▷ Y₂ ≫ (α_ A Y₁ Y₂).hom) = 𝟙 _ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h₁, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id]

/-- Two crossings each cancelled by their reverse give a tensor crossing cancelled by its reverse. -/
theorem cancel_cab {X₁ X₂ Y : C} (c₁ : X₁ ⊗ Y ⟶ Y ⊗ X₁) (c₁' : Y ⊗ X₁ ⟶ X₁ ⊗ Y)
    (c₂ : X₂ ⊗ Y ⟶ Y ⊗ X₂) (c₂' : Y ⊗ X₂ ⟶ X₂ ⊗ Y) (h₁ : c₁ ≫ c₁' = 𝟙 _) (h₂ : c₂ ≫ c₂' = 𝟙 _) :
    ((α_ X₁ X₂ Y).hom ≫ X₁ ◁ c₂ ≫ (α_ X₁ Y X₂).inv ≫ c₁ ▷ X₂ ≫ (α_ Y X₁ X₂).hom) ≫
      ((α_ Y X₁ X₂).inv ≫ c₁' ▷ X₂ ≫ (α_ X₁ Y X₂).hom ≫ X₁ ◁ c₂' ≫ (α_ X₁ X₂ Y).inv) = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h₁, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id]

/-- A passage slides past the associator. -/
theorem slide_assoc {A X Y Z : C} (pX : A ⊗ X ⟶ X ⊗ A) (pY : A ⊗ Y ⟶ Y ⊗ A) (pZ : A ⊗ Z ⟶ Z ⊗ A) :
    A ◁ (α_ X Y Z).hom ≫ ((α_ A X (Y ⊗ Z)).inv ≫ pX ▷ (Y ⊗ Z) ≫ (α_ X A (Y ⊗ Z)).hom ≫
      X ◁ ((α_ A Y Z).inv ≫ pY ▷ Z ≫ (α_ Y A Z).hom ≫ Y ◁ pZ ≫ (α_ Y Z A).inv) ≫
      (α_ X (Y ⊗ Z) A).inv) =
    ((α_ A (X ⊗ Y) Z).inv ≫ ((α_ A X Y).inv ≫ pX ▷ Y ≫ (α_ X A Y).hom ≫ X ◁ pY ≫
      (α_ X Y A).inv) ▷ Z ≫ (α_ (X ⊗ Y) A Z).hom ≫ (X ⊗ Y) ◁ pZ ≫ (α_ (X ⊗ Y) Z A).inv) ≫
      (α_ X Y Z).hom ▷ A := by
  monoidal

/-- A passage slides past the left unitor. -/
theorem slide_leftUnitor {A X : C} (pX : A ⊗ X ⟶ X ⊗ A) :
    A ◁ (λ_ X).hom ≫ pX = ((α_ A (𝟙_ C) X).inv ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ▷ X ≫
      (α_ (𝟙_ C) A X).hom ≫ 𝟙_ C ◁ pX ≫ (α_ (𝟙_ C) X A).inv) ≫ (λ_ X).hom ▷ A := by
  monoidal

/-- A passage slides past the right unitor. -/
theorem slide_rightUnitor {A X : C} (pX : A ⊗ X ⟶ X ⊗ A) :
    A ◁ (ρ_ X).hom ≫ pX = ((α_ A X (𝟙_ C)).inv ≫ pX ▷ 𝟙_ C ≫ (α_ X A (𝟙_ C)).hom ≫
      X ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (α_ X (𝟙_ C) A).inv) ≫ (ρ_ X).hom ▷ A := by
  monoidal

/-- The unit cable is natural. -/
theorem cable_unit_natural {Y Y' : C} (f : Y ⟶ Y') :
    𝟙_ C ◁ f ≫ ((λ_ Y').hom ≫ (ρ_ Y').inv) = ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ f ▷ 𝟙_ C := by
  monoidal

/-- The cabled crossing satisfies the first hexagon identity. -/
theorem hexagon_of_cable {X Y Z : C} (c₁ : X ⊗ Y ⟶ Y ⊗ X) (c₂ : X ⊗ Z ⟶ Z ⊗ X) :
    (α_ X Y Z).hom ≫ ((α_ X Y Z).inv ≫ c₁ ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c₂ ≫ (α_ Y Z X).inv) ≫
      (α_ Y Z X).hom = c₁ ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c₂ := by
  simp

/-- The cabled crossing satisfies the second hexagon identity. -/
theorem hexagon_of_cable' {X Y Z : C} (c₁ : X ⊗ Z ⟶ Z ⊗ X) (c₂ : Y ⊗ Z ⟶ Z ⊗ Y) :
    (α_ X Y Z).inv ≫ ((α_ X Y Z).hom ≫ X ◁ c₂ ≫ (α_ X Z Y).inv ≫ c₁ ▷ Y ≫ (α_ Z X Y).hom) ≫
      (α_ Z X Y).inv = X ◁ c₂ ≫ (α_ X Z Y).inv ≫ c₁ ▷ Y := by
  simp

end Generic

section GenericDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (d : MonoidalDagger C)

/-- The adjoint of `ρ ≫ λ⁻¹` is `λ ≫ ρ⁻¹`. -/
theorem adjoint_unitors {A : C} : d.adjoint ((ρ_ A).hom ≫ (λ_ A).inv) = (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [d.adjoint_comp, ← d.adjoint_leftUnitor, d.adjoint_adjoint, d.adjoint_rightUnitor]

/-- The adjoint of `λ ≫ ρ⁻¹` is `ρ ≫ λ⁻¹`. -/
theorem adjoint_unitors' {A : C} : d.adjoint ((λ_ A).hom ≫ (ρ_ A).inv) = (ρ_ A).hom ≫ (λ_ A).inv := by
  rw [d.adjoint_comp, ← d.adjoint_rightUnitor, d.adjoint_adjoint, d.adjoint_leftUnitor]

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv' (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- The adjoint of a cabled passage step is the reversed step with the adjoint passages. -/
theorem adjoint_passStep {A Y₁ Y₂ : C} (p₁ : A ⊗ Y₁ ⟶ Y₁ ⊗ A) (p₂ : A ⊗ Y₂ ⟶ Y₂ ⊗ A) :
    d.adjoint ((α_ A Y₁ Y₂).inv ≫ p₁ ▷ Y₂ ≫ (α_ Y₁ A Y₂).hom ≫ Y₁ ◁ p₂ ≫ (α_ Y₁ Y₂ A).inv) =
      (α_ Y₁ Y₂ A).hom ≫ Y₁ ◁ d.adjoint p₂ ≫ (α_ Y₁ A Y₂).inv ≫ d.adjoint p₁ ▷ Y₂ ≫
        (α_ A Y₁ Y₂).hom := by
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv', Category.assoc]

/-- The adjoint of a cabled crossing step is the reversed step with the adjoint crossings. -/
theorem adjoint_cabStep {X₁ X₂ Y : C} (c₁ : X₁ ⊗ Y ⟶ Y ⊗ X₁) (c₂ : X₂ ⊗ Y ⟶ Y ⊗ X₂) :
    d.adjoint ((α_ X₁ X₂ Y).hom ≫ X₁ ◁ c₂ ≫ (α_ X₁ Y X₂).inv ≫ c₁ ▷ X₂ ≫ (α_ Y X₁ X₂).hom) =
      (α_ Y X₁ X₂).inv ≫ d.adjoint c₁ ▷ X₂ ≫ (α_ X₁ Y X₂).hom ≫ X₁ ◁ d.adjoint c₂ ≫
        (α_ X₁ X₂ Y).inv := by
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv', Category.assoc]

end GenericDagger

variable {L : Type} {F : Alphabet L}

local notation "W⟨" X "⟩" => (Obj.mk X : Obj F)

variable (sw : ∀ a b : L, (Obj.mk (.letter a) : Obj F) ⊗ (Obj.mk (.letter b) : Obj F) ⟶
  (Obj.mk (.letter b) : Obj F) ⊗ (Obj.mk (.letter a) : Obj F))

/-- The passage of a letter through a word, cabled from the swaps. -/
def pass (a : L) : (Y : Word L) → (W⟨.letter a⟩ ⊗ W⟨Y⟩ ⟶ W⟨Y⟩ ⊗ W⟨.letter a⟩)
  | .empty => (ρ_ W⟨.letter a⟩).hom ≫ (λ_ W⟨.letter a⟩).inv
  | .letter b => sw a b
  | .tensor Y₁ Y₂ => (α_ W⟨.letter a⟩ W⟨Y₁⟩ W⟨Y₂⟩).inv ≫ pass a Y₁ ▷ W⟨Y₂⟩ ≫
      (α_ W⟨Y₁⟩ W⟨.letter a⟩ W⟨Y₂⟩).hom ≫ W⟨Y₁⟩ ◁ pass a Y₂ ≫ (α_ W⟨Y₁⟩ W⟨Y₂⟩ W⟨.letter a⟩).inv

/-- The crossing of two words, cabled from the passages of the letters of the first. -/
def cab : (X Y : Word L) → (W⟨X⟩ ⊗ W⟨Y⟩ ⟶ W⟨Y⟩ ⊗ W⟨X⟩)
  | .empty, Y => (λ_ W⟨Y⟩).hom ≫ (ρ_ W⟨Y⟩).inv
  | .letter a, Y => pass sw a Y
  | .tensor X₁ X₂, Y => (α_ W⟨X₁⟩ W⟨X₂⟩ W⟨Y⟩).hom ≫ W⟨X₁⟩ ◁ cab X₂ Y ≫
      (α_ W⟨X₁⟩ W⟨Y⟩ W⟨X₂⟩).inv ≫ cab X₁ Y ▷ W⟨X₂⟩ ≫ (α_ W⟨Y⟩ W⟨X₁⟩ W⟨X₂⟩).hom

/-- A generator as a generated map. -/
abbrev genHom {X Y : Word L} (g : F.Gen X Y) : W⟨X⟩ ⟶ W⟨Y⟩ :=
  Obj.ofMem (F.read g) (F.gen_mem g)

/-- **The checks on the swaps** (for Lemma 43.1): unitary, involutive, and each letter
slides through each generator by its passage. -/
structure SwapChecks : Prop where
  adjoint : ∀ a b, Obj.adjoint (sw a b) = sw b a
  involutive : ∀ a b, sw a b ≫ sw b a = 𝟙 _
  slide : ∀ {X Y : Word L} (g : F.Gen X Y) (a : L),
    W⟨.letter a⟩ ◁ genHom g ≫ pass sw a Y = pass sw a X ≫ genHom g ▷ W⟨.letter a⟩

variable {sw}

/-- Cabling past the empty word is the unitors. -/
theorem cab_empty_right : ∀ X : Word L, cab sw X .empty = (ρ_ W⟨X⟩).hom ≫ (λ_ W⟨X⟩).inv
  | .empty => by simp only [cab]; monoidal
  | .letter a => rfl
  | .tensor X₁ X₂ => by
    simp only [cab]
    rw [cab_empty_right X₁, cab_empty_right X₂]
    monoidal

/-- Cabling past a tensor word is cabling past each factor between associators. -/
theorem cab_tensor_right : ∀ X Y₁ Y₂ : Word L,
    cab sw X (.tensor Y₁ Y₂) = (α_ W⟨X⟩ W⟨Y₁⟩ W⟨Y₂⟩).inv ≫ cab sw X Y₁ ▷ W⟨Y₂⟩ ≫
      (α_ W⟨Y₁⟩ W⟨X⟩ W⟨Y₂⟩).hom ≫ W⟨Y₁⟩ ◁ cab sw X Y₂ ≫ (α_ W⟨Y₁⟩ W⟨Y₂⟩ W⟨X⟩).inv
  | .empty, Y₁, Y₂ => by simp only [cab]; monoidal
  | .letter a, Y₁, Y₂ => rfl
  | .tensor X₁ X₂, Y₁, Y₂ => by
    have e : cab sw (.tensor X₁ X₂) (.tensor Y₁ Y₂) =
        (α_ W⟨X₁⟩ W⟨X₂⟩ (W⟨Y₁⟩ ⊗ W⟨Y₂⟩)).hom ≫ W⟨X₁⟩ ◁ cab sw X₂ (.tensor Y₁ Y₂) ≫
          (α_ W⟨X₁⟩ (W⟨Y₁⟩ ⊗ W⟨Y₂⟩) W⟨X₂⟩).inv ≫ cab sw X₁ (.tensor Y₁ Y₂) ▷ W⟨X₂⟩ ≫
          (α_ (W⟨Y₁⟩ ⊗ W⟨Y₂⟩) W⟨X₁⟩ W⟨X₂⟩).hom := rfl
    rw [e, cab_tensor_right X₁ Y₁ Y₂, cab_tensor_right X₂ Y₁ Y₂]
    have e₁ : cab sw (.tensor X₁ X₂) Y₁ = (α_ W⟨X₁⟩ W⟨X₂⟩ W⟨Y₁⟩).hom ≫ W⟨X₁⟩ ◁ cab sw X₂ Y₁ ≫
        (α_ W⟨X₁⟩ W⟨Y₁⟩ W⟨X₂⟩).inv ≫ cab sw X₁ Y₁ ▷ W⟨X₂⟩ ≫
        (α_ W⟨Y₁⟩ W⟨X₁⟩ W⟨X₂⟩).hom := rfl
    have e₂ : cab sw (.tensor X₁ X₂) Y₂ = (α_ W⟨X₁⟩ W⟨X₂⟩ W⟨Y₂⟩).hom ≫ W⟨X₁⟩ ◁ cab sw X₂ Y₂ ≫
        (α_ W⟨X₁⟩ W⟨Y₂⟩ W⟨X₂⟩).inv ≫ cab sw X₁ Y₂ ▷ W⟨X₂⟩ ≫
        (α_ W⟨Y₂⟩ W⟨X₁⟩ W⟨X₂⟩).hom := rfl
    rw [e₁, e₂]
    set c21 := cab sw X₂ Y₁
    set c22 := cab sw X₂ Y₂
    set c11 := cab sw X₁ Y₁
    set c12 := cab sw X₁ Y₂
    calc _ = 𝟙 _ ⊗≫ W⟨X₁⟩ ◁ c21 ▷ W⟨Y₂⟩ ⊗≫
          ((W⟨X₁⟩ ⊗ W⟨Y₁⟩) ◁ c22 ≫ c11 ▷ (W⟨Y₂⟩ ⊗ W⟨X₂⟩)) ⊗≫
          W⟨Y₁⟩ ◁ c12 ▷ W⟨X₂⟩ ⊗≫ 𝟙 ((W⟨Y₁⟩ ⊗ W⟨Y₂⟩) ⊗ (W⟨X₁⟩ ⊗ W⟨X₂⟩)) := by monoidal
      _ = 𝟙 _ ⊗≫ W⟨X₁⟩ ◁ c21 ▷ W⟨Y₂⟩ ⊗≫
          (c11 ▷ (W⟨X₂⟩ ⊗ W⟨Y₂⟩) ≫ (W⟨Y₁⟩ ⊗ W⟨X₁⟩) ◁ c22) ⊗≫
          W⟨Y₁⟩ ◁ c12 ▷ W⟨X₂⟩ ⊗≫ 𝟙 ((W⟨Y₁⟩ ⊗ W⟨Y₂⟩) ⊗ (W⟨X₁⟩ ⊗ W⟨X₂⟩)) := by
        rw [whisker_exchange]
      _ = _ := by monoidal

/-- The passage of a letter followed by the cabling back is the identity. -/
theorem pass_cab (a : L) (h : SwapChecks sw) :
    ∀ Y : Word L, pass sw a Y ≫ cab sw Y (.letter a) = 𝟙 _
  | .empty => by simp only [pass, cab]; monoidal
  | .letter b => h.involutive a b
  | .tensor Y₁ Y₂ => cancel_pass _ _ _ _ (pass_cab a h Y₁) (pass_cab a h Y₂)

/-- Cabling twice is the identity. -/
theorem cab_cab (h : SwapChecks sw) : ∀ X Y : Word L, cab sw X Y ≫ cab sw Y X = 𝟙 _
  | .empty, Y => by
    rw [cab_empty_right]; simp only [cab]; monoidal
  | .letter a, Y => pass_cab a h Y
  | .tensor X₁ X₂, Y => by
    rw [cab_tensor_right]
    exact cancel_cab _ _ _ _ (cab_cab h X₁ Y) (cab_cab h X₂ Y)

local notation "dF" => Obj.monoidalDagger F

/-- The adjoint of the passage of a letter is the cabling back. -/
theorem adjoint_pass (a : L) (h : SwapChecks sw) :
    ∀ Y : Word L, (dF).adjoint (pass sw a Y) = cab sw Y (.letter a)
  | .empty => adjoint_unitors (dF)
  | .letter b => h.adjoint a b
  | .tensor Y₁ Y₂ => by
    have e := adjoint_passStep (dF) (pass sw a Y₁) (pass sw a Y₂)
    rw [adjoint_pass a h Y₁, adjoint_pass a h Y₂] at e
    exact e

/-- Under the swap checks, the adjoint of the cabled crossing of `X, Y` is that of `Y, X`. -/
theorem adjoint_cab (h : SwapChecks sw) : ∀ X Y : Word L, (dF).adjoint (cab sw X Y) = cab sw Y X
  | .empty, Y => by
    rw [cab_empty_right]
    exact adjoint_unitors' (dF)
  | .letter a, Y => adjoint_pass a h Y
  | .tensor X₁ X₂, Y => by
    rw [cab_tensor_right]
    have e := adjoint_cabStep (dF) (cab sw X₁ Y) (cab sw X₂ Y)
    rw [adjoint_cab h X₁ Y, adjoint_cab h X₂ Y] at e
    exact e

/-- A letter slides through a map by its passage. -/
def Slides (a : L) {Y Y' : Word L} (f : W⟨Y⟩ ⟶ W⟨Y'⟩) : Prop :=
  W⟨.letter a⟩ ◁ f ≫ pass sw a Y' = pass sw a Y ≫ f ▷ W⟨.letter a⟩

variable (sw) in
/-- Maps sliding past a letter are closed under composition. -/
theorem slides_comp (a : L) {Y Y' Y'' : Word L} {f : W⟨Y⟩ ⟶ W⟨Y'⟩} {g : W⟨Y'⟩ ⟶ W⟨Y''⟩}
    (hf : Slides (sw := sw) a f) (hg : Slides (sw := sw) a g) : Slides (sw := sw) a (f ≫ g) := by
  unfold Slides at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    comp_whiskerRight]

/-- Maps through which a letter slides are closed under tensor products. -/
theorem slides_tensor (a : L) {Y Y' Z Z' : Word L} {f : W⟨Y⟩ ⟶ W⟨Y'⟩} {g : W⟨Z⟩ ⟶ W⟨Z'⟩}
    (hf : Slides (sw := sw) a f) (hg : Slides (sw := sw) a g) :
    Slides (sw := sw) a (Y := .tensor Y Z) (Y' := .tensor Y' Z') (f ⊗ₘ g) :=
  slide_tensor f g _ _ _ _ hf hg

/-- Maps through which a letter slides are closed under adjoints. -/
theorem slides_adjoint (a : L) (h : SwapChecks sw) {Y Y' : Word L} {f : W⟨Y⟩ ⟶ W⟨Y'⟩}
    (hf : Slides (sw := sw) a f) : Slides (sw := sw) a ((dF).adjoint f) := by
  unfold Slides at *
  have hp : ∀ Z : Word L, pass sw a Z ≫ (dF).adjoint (pass sw a Z) = 𝟙 _ := fun Z => by
    rw [adjoint_pass a h]; exact pass_cab a h Z
  have hp' : ∀ Z : Word L, (dF).adjoint (pass sw a Z) ≫ pass sw a Z = 𝟙 _ := fun Z => by
    rw [adjoint_pass a h]; exact cab_cab h Z (.letter a)
  have e := congrArg (dF).adjoint hf
  simp only [(dF).adjoint_comp, (dF).adjoint_whiskerLeft, (dF).adjoint_whiskerRight] at e
  calc W⟨.letter a⟩ ◁ (dF).adjoint f ≫ pass sw a Y
      = pass sw a Y' ≫ ((dF).adjoint (pass sw a Y') ≫ W⟨.letter a⟩ ◁ (dF).adjoint f) ≫
          pass sw a Y := by simp only [← Category.assoc]; rw [hp, Category.id_comp]
    _ = pass sw a Y' ≫ (dF).adjoint f ▷ W⟨.letter a⟩ := by
        rw [e]; simp only [Category.assoc, hp', Category.comp_id]

/-- Maps through which a letter slides are closed under sums. -/
theorem slides_add (a : L) {Y Y' : Word L} {f g : W⟨Y⟩ ⟶ W⟨Y'⟩}
    (hf : Slides (sw := sw) a f) (hg : Slides (sw := sw) a g) : Slides (sw := sw) a (f + g) := by
  unfold Slides at *
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- Maps through which a letter slides are closed under scalars. -/
theorem slides_smul (a : L) (c : ℂ) {Y Y' : Word L} {f : W⟨Y⟩ ⟶ W⟨Y'⟩}
    (hf : Slides (sw := sw) a f) : Slides (sw := sw) a (c • f) := by
  unfold Slides at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

/-- A letter slides through the zero map. -/
theorem slides_zero (a : L) {Y Y' : Word L} : Slides (sw := sw) a (0 : W⟨Y⟩ ⟶ W⟨Y'⟩) := by
  unfold Slides
  simp

/-- Under the swap checks every letter slides through every diagram. -/
theorem slides_diagram (a : L) (h : SwapChecks sw) {Y Y' : Word L} (D : Diagram F.Gen Y Y') :
    Slides (sw := sw) a (Obj.ofMem (F.read' D) (F.read_mem D) : W⟨Y⟩ ⟶ W⟨Y'⟩) := by
  induction D with
  | gen g => exact h.slide g a
  | id X =>
    rw [show (Obj.ofMem (F.read' (.id X)) (F.read_mem _) : W⟨X⟩ ⟶ W⟨X⟩) = 𝟙 W⟨X⟩ from
      Obj.read_injective rfl]
    unfold Slides; simp
  | assoc X Y Z =>
    rw [show (Obj.ofMem (F.read' (.assoc X Y Z)) (F.read_mem _) :
        W⟨.tensor (.tensor X Y) Z⟩ ⟶ W⟨.tensor X (.tensor Y Z)⟩) = (α_ W⟨X⟩ W⟨Y⟩ W⟨Z⟩).hom from
      Obj.read_injective rfl]
    exact slide_assoc (pass sw a X) (pass sw a Y) (pass sw a Z)
  | unitL X =>
    rw [show (Obj.ofMem (F.read' (.unitL X)) (F.read_mem _) : W⟨.tensor .empty X⟩ ⟶ W⟨X⟩) =
      (λ_ W⟨X⟩).hom from Obj.read_injective rfl]
    exact slide_leftUnitor (pass sw a X)
  | unitR X =>
    rw [show (Obj.ofMem (F.read' (.unitR X)) (F.read_mem _) : W⟨.tensor X .empty⟩ ⟶ W⟨X⟩) =
      (ρ_ W⟨X⟩).hom from Obj.read_injective rfl]
    exact slide_rightUnitor (pass sw a X)
  | @comp X Y Z g k ihg ihk =>
    rw [show (Obj.ofMem (F.read' (.comp g k)) (F.read_mem _) : W⟨X⟩ ⟶ W⟨Z⟩) =
      Obj.ofMem (F.read' g) (F.read_mem g) ≫ (Obj.ofMem (F.read' k) (F.read_mem k) : W⟨Y⟩ ⟶ W⟨Z⟩)
      from Obj.read_injective rfl]
    exact slides_comp sw a ihg ihk
  | @tensor X Y Z W g k ihg ihk =>
    rw [show (Obj.ofMem (F.read' (.tensor g k)) (F.read_mem _) :
        W⟨.tensor X Z⟩ ⟶ W⟨.tensor Y W⟩) =
      ((Obj.ofMem (F.read' g) (F.read_mem g) : W⟨X⟩ ⟶ W⟨Y⟩) ⊗ₘ
        (Obj.ofMem (F.read' k) (F.read_mem k) : W⟨Z⟩ ⟶ W⟨W⟩)) from Obj.read_injective rfl]
    exact slides_tensor a ihg ihk
  | @adjoint X Y g ih =>
    rw [show (Obj.ofMem (F.read' (.adjoint g)) (F.read_mem _) : W⟨Y⟩ ⟶ W⟨X⟩) =
      (dF).adjoint (Obj.ofMem (F.read' g) (F.read_mem g) : W⟨X⟩ ⟶ W⟨Y⟩) from
      Obj.read_injective rfl]
    exact slides_adjoint a h ih

/-- **Every letter slides through every generated map** by its passage. -/
theorem pass_natural (a : L) (h : SwapChecks sw) {Y Y' : Word L} {m : Mat F.dim Y Y'}
    (hm : m ∈ F.homSpan Y Y') : Slides (sw := sw) a (Obj.ofMem m hm : W⟨Y⟩ ⟶ W⟨Y'⟩) := by
  have key : ∀ m ∈ F.homSpan Y Y', ∀ hm : m ∈ F.homSpan Y Y',
      Slides (sw := sw) a (Obj.ofMem m hm : W⟨Y⟩ ⟶ W⟨Y'⟩) := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, rfl⟩ := hx
      intro _
      exact slides_diagram a h D
    | zero =>
      intro hz
      rw [show (Obj.ofMem 0 hz : W⟨Y⟩ ⟶ W⟨Y'⟩) = 0 from Obj.read_injective rfl]
      exact slides_zero a
    | add x y hx hy ihx ihy =>
      intro hxy
      rw [show (Obj.ofMem (x + y) hxy : W⟨Y⟩ ⟶ W⟨Y'⟩) =
        Obj.ofMem x hx + Obj.ofMem y hy from Obj.read_injective rfl]
      exact slides_add a (ihx hx) (ihy hy)
    | smul c x hx ih =>
      intro hcx
      rw [show (Obj.ofMem (c • x) hcx : W⟨Y⟩ ⟶ W⟨Y'⟩) = c • Obj.ofMem x hx from
        Obj.read_injective rfl]
      exact slides_smul a c (ih hx)
  exact key m hm hm

/-- Under the swap checks the cabling is natural in the second word. -/
theorem cab_natural_right (h : SwapChecks sw) {Y Y' : Word L} (f : W⟨Y⟩ ⟶ W⟨Y'⟩) :
    ∀ X : Word L, W⟨X⟩ ◁ f ≫ cab sw X Y' = cab sw X Y ≫ f ▷ W⟨X⟩
  | .empty => cable_unit_natural f
  | .letter a => pass_natural a h f.2
  | .tensor X₁ X₂ =>
    cable_natural f _ _ _ _ (cab_natural_right h f X₁) (cab_natural_right h f X₂)

/-- Under the swap checks the cabling is natural in the first word. -/
theorem cab_natural_left (h : SwapChecks sw) {X X' : Word L} (f : W⟨X⟩ ⟶ W⟨X'⟩) (Z : Word L) :
    f ▷ W⟨Z⟩ ≫ cab sw X' Z = cab sw X Z ≫ W⟨Z⟩ ◁ f := by
  have n := cab_natural_right h f Z
  calc f ▷ W⟨Z⟩ ≫ cab sw X' Z
      = cab sw X Z ≫ (cab sw Z X ≫ f ▷ W⟨Z⟩) ≫ cab sw X' Z := by
        simp only [← Category.assoc]; rw [cab_cab h, Category.id_comp]
    _ = cab sw X Z ≫ W⟨Z⟩ ◁ f := by
        rw [← n]; simp only [Category.assoc, cab_cab h, Category.comp_id]

variable (sw) in
/-- **The passage of the generated maps** cabled from the swaps. -/
def swapPassage (h : SwapChecks sw) : Passage F where
  c X Y := Obj.read (cab sw X Y)
  mem X Y := (cab sw X Y).2
  unitary_left X Y := by
    have := congrArg Obj.read (cab_cab h X Y)
    rw [← adjoint_cab h X Y] at this
    exact this
  unitary_right X Y := by
    have := congrArg Obj.read (cab_cab h Y X)
    rw [← adjoint_cab h X Y] at this
    exact this
  natural_right X {Y Z} {f} hf := congrArg Obj.read (cab_natural_right h (Obj.ofMem f hf) X)
  natural_left {X Y} {f} hf Z := congrArg Obj.read (cab_natural_left h (Obj.ofMem f hf) Z)
  hexagon_forward X Y Z := by
    have e : (α_ W⟨X⟩ W⟨Y⟩ W⟨Z⟩).hom ≫ cab sw X (.tensor Y Z) ≫ (α_ W⟨Y⟩ W⟨Z⟩ W⟨X⟩).hom =
        cab sw X Y ▷ W⟨Z⟩ ≫ (α_ W⟨Y⟩ W⟨X⟩ W⟨Z⟩).hom ≫ W⟨Y⟩ ◁ cab sw X Z := by
      rw [cab_tensor_right]; exact hexagon_of_cable _ _
    exact congrArg Obj.read e
  hexagon_reverse X Y Z := by
    have e : (α_ W⟨X⟩ W⟨Y⟩ W⟨Z⟩).inv ≫ cab sw (.tensor X Y) Z ≫ (α_ W⟨Z⟩ W⟨X⟩ W⟨Y⟩).inv =
        W⟨X⟩ ◁ cab sw Y Z ≫ (α_ W⟨X⟩ W⟨Z⟩ W⟨Y⟩).inv ≫ cab sw X Z ▷ W⟨Y⟩ := by
      exact hexagon_of_cable' _ _
    have a1 := Obj.read_associator_inv W⟨Z⟩ W⟨X⟩ W⟨Y⟩
    have a2 := Obj.read_associator_inv W⟨X⟩ W⟨Y⟩ W⟨Z⟩
    have a3 := Obj.read_associator_inv W⟨X⟩ W⟨Z⟩ W⟨Y⟩
    erw [← a1, ← a2, ← a3]
    exact congrArg Obj.read e

variable (sw) in
/-- **The symmetric category of generated maps** (for Lemma 43.1) with the supplied swaps. -/
@[instance_reducible]
def swapSymmetric (h : SwapChecks sw) : SymmetricCategory (Obj F) :=
  Obj.symmetricOfPassage (swapPassage sw h) fun X Y => congrArg Obj.read (cab_cab h X Y)

/-- Under the swap checks, the braiding of two letters is their listed swap. -/
theorem swapSymmetric_braiding_letter (h : SwapChecks sw) (a b : L) :
    letI := swapSymmetric sw h
    (β_ W⟨.letter a⟩ W⟨.letter b⟩).hom = sw a b := rfl

/-- Under the swap checks, the braiding is unitary. -/
theorem swapSymmetric_unitary (h : SwapChecks sw) (X Y : Obj F) :
    letI := swapSymmetric sw h
    (dF).adjoint (β_ X Y).hom = (β_ X Y).inv := by
  let _ := swapSymmetric sw h
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  exact adjoint_cab h X.word Y.word

end SymPlGH.Decision.Spaces.Fibres
