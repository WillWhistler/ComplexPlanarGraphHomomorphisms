module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Exchanging nested cups in a symmetric category

Theorem 13.32, the four-leg calculation: on `XY` the nested cups are `r_{XY} = (1_Ȳ r_X 1_Y) r_Y` and
`s_{XY} = (1_X s_Y 1_X̄) s_X`, and exchanging the halves of `r_{XY}` gives `ε_X ε_Y s_{XY}`. To see it,
separate the cups by sliding the `Ȳ` leg past the whole of `r_X` by naturality, exchange the two legs of each
cup, and slide the `X̄` leg past `s_Y`; both sides are the same permutation of the four legs.

`nest μ ν` places the state `ν` inside the state `μ`. It is the product of the two states
followed by the interchange `tensorμ` and one exchange (`nest_eq`). The interchange
commutes with the symmetry up to exchanges of the factors (`tensorμ_braiding`,
`braiding_tensorμ`), which gives the four-leg identity `nest_braiding`: exchanging the
halves of a nested pair of states is the nested pair of the exchanged states.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The interchange commutes with the symmetry of the two outer factors. -/
@[reassoc]
theorem tensorμ_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ X₁ ◁ ((β_ X₂ Y₁).hom ≫ (β_ Y₁ X₂).hom) ▷ Y₂ ⊗≫ (β_ X₁ X₂).hom ▷ (Y₁ ⊗ Y₂)
          ⊗≫ (X₂ ⊗ X₁) ◁ (β_ Y₁ Y₂).hom ⊗≫ X₂ ◁ (β_ X₁ Y₂).hom ▷ Y₁ ⊗≫ 𝟙 _ := by
          monoidal
    _ = _ := by
          rw [SymmetricCategory.symmetry]
          monoidal

/-- The symmetry of two products commutes with the interchange up to exchanges. -/
@[reassoc]
theorem braiding_tensorμ (X₁ X₂ Y₁ Y₂ : C) :
    (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ =
      tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂) ⊗≫
          (Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom ⊗≫ Y₁ ◁ ((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ X₂ ⊗≫ 𝟙 _ := by
          monoidal
    _ = _ := by
          rw [SymmetricCategory.symmetry]
          monoidal

/-- The state `ν` placed inside the state `μ`: `(1_P ν 1_Q) μ`. -/
def nest {P Q R S : C} (μ : 𝟙_ C ⟶ P ⊗ Q) (ν : 𝟙_ C ⟶ R ⊗ S) : 𝟙_ C ⟶ (P ⊗ R) ⊗ (S ⊗ Q) :=
  μ ≫ P ◁ (λ_ Q).inv ≫ P ◁ ν ▷ Q ≫ (α_ P (R ⊗ S) Q).inv ≫ (α_ P R S).inv ▷ Q ≫
    (α_ (P ⊗ R) S Q).hom

/-- A nested state is the product of the states, the interchange and one exchange. -/
theorem nest_eq {P Q R S : C} (μ : 𝟙_ C ⟶ P ⊗ Q) (ν : 𝟙_ C ⟶ R ⊗ S) :
    nest μ ν = (λ_ (𝟙_ C)).inv ≫ (μ ⊗ₘ ν) ≫ tensorμ P Q R S ≫ (P ⊗ R) ◁ (β_ Q S).hom := by
  have key : Q ◁ ν ≫ (β_ Q (R ⊗ S)).hom = (β_ Q (𝟙_ C)).hom ≫ ν ▷ Q :=
    BraidedCategory.braiding_naturality_right Q ν
  have unit : (β_ Q (𝟙_ C)).hom = (ρ_ Q).hom ≫ (λ_ Q).inv := by
    exact braiding_tensorUnit_right Q
  have hexagon := BraidedCategory.braiding_tensor_right_hom Q R S
  calc nest μ ν = 𝟙 _ ⊗≫ μ ⊗≫ P ◁ (Q ◁ ν ≫ (β_ Q (R ⊗ S)).hom) ⊗≫ 𝟙 _ := by
        rw [key, unit]; unfold nest; monoidal
    _ = _ := by
        rw [hexagon]
        simp only [tensorμ, tensorHom_def, Category.assoc]
        monoidal

/-- Two states commute in a product. -/
theorem state_tensor_comm {A B : C} (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (β_ A B).hom = (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ f) := by
  rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
  monoidal

/-- **The four-leg identity** (Theorem 13.32): exchanging the halves of the nested state
`(1 η₁ 1) η₂` gives the nested state of the exchanged states. -/
theorem nest_braiding {A₁ B₁ A₂ B₂ : C} (η₁ : 𝟙_ C ⟶ B₁ ⊗ A₁) (η₂ : 𝟙_ C ⟶ B₂ ⊗ A₂) :
    nest η₂ η₁ ≫ (β_ (B₂ ⊗ B₁) (A₁ ⊗ A₂)).hom =
      nest (η₁ ≫ (β_ B₁ A₁).hom) (η₂ ≫ (β_ B₂ A₂).hom) := by
  rw [nest_eq, nest_eq]
  simp only [Category.assoc]
  have e₁ : (B₂ ⊗ B₁) ◁ (β_ A₂ A₁).hom ≫ (β_ (B₂ ⊗ B₁) (A₁ ⊗ A₂)).hom =
      (β_ (B₂ ⊗ B₁) (A₂ ⊗ A₁)).hom ≫ (β_ A₂ A₁).hom ▷ (B₂ ⊗ B₁) :=
    BraidedCategory.braiding_naturality_right _ _
  have swap := state_tensor_comm (η₁ ≫ (β_ B₁ A₁).hom) (η₂ ≫ (β_ B₂ A₂).hom)
  have last : ((β_ A₁ A₂).hom ⊗ₘ (β_ B₁ B₂).hom) ≫ (β_ A₂ A₁).hom ▷ (B₂ ⊗ B₁) =
      (A₁ ⊗ A₂) ◁ (β_ B₁ B₂).hom := by
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, Category.comp_id]
  rw [e₁, tensorμ_braiding_assoc, tensorHom_comp_tensorHom_assoc, ← reassoc_of% swap,
    braiding_tensorμ_assoc, last]

end SymPlGH.Tensor.Symmetry
