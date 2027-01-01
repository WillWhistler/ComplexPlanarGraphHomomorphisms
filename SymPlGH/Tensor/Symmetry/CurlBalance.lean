module

public import SymPlGH.Literature.RightTensorCurl
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The curl of a tensor product

Theorem 13.32 (the four-leg calculation for nested cups) and Lemma 17.16
(the double crossing is the bicharacter of the grades). In a braided monoidal category the right
curl `(1 ⊗ k)(c_{Z,Z} ⊗ 1)(1 ⊗ c)` of a cup `c` and a cap `k` is the bend of `c` against the cap
`k` precomposed with the inverse crossing (`rightTensorCurl_eq_bend`). For nested cups and caps the
curl of `X ⊗ Y` is the double crossing of `X` and `Y` followed by the tensor product of the two
curls (`rightTensorCurl_nest`): the ribbon balance of the curl.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The right curl is a bend**: the cup bent against the cap precomposed with the inverse
crossing. -/
theorem rightTensorCurl_eq_bend {Z D : C} (c : 𝟙_ C ⟶ Z ⊗ D) (k : Z ⊗ D ⟶ 𝟙_ C) :
    rightTensorCurl c k (β_ Z Z).hom =
      (λ_ Z).inv ≫ c ▷ Z ≫ (α_ Z D Z).hom ≫ Z ◁ ((β_ Z D).inv ≫ k) ≫ (ρ_ Z).hom := by
  have hex : (α_ Z Z D).inv ≫ (β_ Z Z).hom ▷ D ≫ (α_ Z Z D).hom =
      (β_ Z (Z ⊗ D)).hom ≫ (α_ Z D Z).hom ≫ Z ◁ (β_ Z D).inv := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
  have slide : Z ◁ c ≫ (β_ Z (Z ⊗ D)).hom = (β_ Z (𝟙_ C)).hom ≫ c ▷ Z :=
    BraidedCategory.braiding_naturality_right Z c
  calc
    _ = (ρ_ Z).inv ≫ (Z ◁ c ≫ (β_ Z (Z ⊗ D)).hom) ≫ (α_ Z D Z).hom ≫ Z ◁ (β_ Z D).inv ≫
        Z ◁ k ≫ (ρ_ Z).hom := by
      simp only [rightTensorCurl, Category.assoc]
      rw [reassoc_of% hex]
    _ = _ := by
      rw [slide, braiding_tensorUnit_right]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]

variable {X DX Y DY : C}

/-- The cup `c_Y` placed inside the cup `c_X`. -/
def nestCup (cX : 𝟙_ C ⟶ X ⊗ DX) (cY : 𝟙_ C ⟶ Y ⊗ DY) : 𝟙_ C ⟶ (X ⊗ Y) ⊗ (DY ⊗ DX) :=
  cX ≫ X ◁ (λ_ DX).inv ≫ X ◁ cY ▷ DX ≫ (α_ X (Y ⊗ DY) DX).inv ≫ (α_ X Y DY).inv ▷ DX ≫
    (α_ (X ⊗ Y) DY DX).hom

/-- The cap `k_Y` placed inside the cap `k_X`. -/
def nestCap (kX : X ⊗ DX ⟶ 𝟙_ C) (kY : Y ⊗ DY ⟶ 𝟙_ C) : (X ⊗ Y) ⊗ (DY ⊗ DX) ⟶ 𝟙_ C :=
  (α_ (X ⊗ Y) DY DX).inv ≫ (α_ X Y DY).hom ▷ DX ≫ (α_ X (Y ⊗ DY) DX).hom ≫ X ◁ kY ▷ DX ≫
    X ◁ (λ_ DX).hom ≫ kX

/-- The reversed cap `κ_X` placed inside the reversed cap `κ_Y`. -/
def capPair (κX : DX ⊗ X ⟶ 𝟙_ C) (κY : DY ⊗ Y ⟶ 𝟙_ C) : (DY ⊗ DX) ⊗ (X ⊗ Y) ⟶ 𝟙_ C :=
  (α_ DY DX (X ⊗ Y)).hom ≫ DY ◁ (α_ DX X Y).inv ≫ DY ◁ κX ▷ Y ≫ DY ◁ (λ_ Y).hom ≫ κY

/-- **The four-crossing identity for nested caps.** Crossing the block `X ⊗ Y` over `DY ⊗ DX`,
then the double crossing of `X` and `Y`, then the reversed nested caps, is the nested cap of the
crossed caps. -/
theorem braiding_capPair (κX : DX ⊗ X ⟶ 𝟙_ C) (κY : DY ⊗ Y ⟶ 𝟙_ C) :
    (β_ (X ⊗ Y) (DY ⊗ DX)).hom ≫ (DY ⊗ DX) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ capPair κX κY =
      nestCap ((β_ X DX).hom ≫ κX) ((β_ Y DY).hom ≫ κY) := by
  have n1 : (β_ Y X).hom ▷ DY ≫ (β_ (X ⊗ Y) DY).hom =
      (β_ (Y ⊗ X) DY).hom ≫ DY ◁ (β_ Y X).hom := BraidedCategory.braiding_naturality_left _ _
  have n2 : (β_ Y (X ⊗ DX)).hom ≫ ((β_ X DX).hom ≫ κX) ▷ Y =
      Y ◁ ((β_ X DX).hom ≫ κX) ≫ (β_ Y (𝟙_ C)).hom :=
    (BraidedCategory.braiding_naturality_right Y _).symm
  have n3 : (β_ X (Y ⊗ DY)).hom ≫ ((β_ Y DY).hom ≫ κY) ▷ X =
      X ◁ ((β_ Y DY).hom ≫ κY) ≫ (β_ X (𝟙_ C)).hom :=
    (BraidedCategory.braiding_naturality_right X _).symm
  calc
    _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ (((β_ Y X).hom ▷ DY ≫ (β_ (X ⊗ Y) DY).hom) ▷ DX) ⊗≫
        DY ◁ (β_ (X ⊗ Y) DX).hom ⊗≫ DY ◁ κX ▷ Y ⊗≫ κY := by
      rw [← BraidedCategory.braiding_naturality_left_assoc]
      simp only [capPair, BraidedCategory.braiding_tensor_right_hom, comp_whiskerRight,
        monoidalComp, Category.assoc]
      monoidal
    _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ (β_ (Y ⊗ X) DY).hom ▷ DX ⊗≫
        DY ◁ ((β_ Y (X ⊗ DX)).hom ≫ ((β_ X DX).hom ≫ κX) ▷ Y) ⊗≫ κY := by
      rw [n1]
      simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
        comp_whiskerRight, whiskerLeft_comp, monoidalComp, Category.assoc]
      monoidal
    _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ Y ◁ (β_ X DY).hom ▷ DX ⊗≫
        Y ◁ DY ◁ ((β_ X DX).hom ≫ κX) ⊗≫ ((β_ Y DY).hom ≫ κY) := by
      calc
        _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ Y ◁ (β_ X DY).hom ▷ DX ⊗≫
            ((β_ Y DY).hom ▷ (X ⊗ DX) ≫ (DY ⊗ Y) ◁ ((β_ X DX).hom ≫ κX)) ⊗≫ κY := by
          rw [n2, braiding_tensorUnit_right]
          simp only [BraidedCategory.braiding_tensor_left_hom, comp_whiskerRight, whiskerLeft_comp,
            monoidalComp, Category.assoc]
          monoidal
        _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ Y ◁ (β_ X DY).hom ▷ DX ⊗≫
            ((Y ⊗ DY) ◁ ((β_ X DX).hom ≫ κX) ≫ (β_ Y DY).hom ▷ 𝟙_ C) ⊗≫ κY := by
          rw [← whisker_exchange]
        _ = _ := by
          simp only [monoidalComp]
          monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X (Y ⊗ DY)).hom ≫ ((β_ Y DY).hom ≫ κY) ▷ X) ▷ DX ⊗≫
        ((β_ X DX).hom ≫ κX) := by
      calc
        _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ Y ◁ (β_ X DY).hom ▷ DX ⊗≫
            ((Y ⊗ DY) ◁ ((β_ X DX).hom ≫ κX) ≫ ((β_ Y DY).hom ≫ κY) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          simp only [monoidalComp]
          monoidal
        _ = ((β_ X Y).hom ▷ (DY ⊗ DX)) ⊗≫ Y ◁ (β_ X DY).hom ▷ DX ⊗≫
            (((β_ Y DY).hom ≫ κY) ▷ (X ⊗ DX) ≫ 𝟙_ C ◁ ((β_ X DX).hom ≫ κX)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
        _ = _ := by
          simp only [BraidedCategory.braiding_tensor_right_hom, comp_whiskerRight, whiskerLeft_comp,
            monoidalComp, Category.assoc]
          monoidal
    _ = _ := by
      rw [n3, braiding_tensorUnit_right]
      simp only [nestCap, comp_whiskerRight, whiskerLeft_comp, monoidalComp, Category.assoc]
      monoidal

/-- The bend of a cup against a reversed cap. -/
def curlBend {W D : C} (c : 𝟙_ C ⟶ W ⊗ D) (κ : D ⊗ W ⟶ 𝟙_ C) : W ⟶ W :=
  (λ_ W).inv ≫ c ▷ W ≫ (α_ W D W).hom ≫ W ◁ κ ≫ (ρ_ W).hom

omit [BraidedCategory C] in
/-- Curls commute with left whiskering. -/
theorem curlBend_whiskerLeft {W D : C} (c : 𝟙_ C ⟶ W ⊗ D) (κ : D ⊗ W ⟶ 𝟙_ C) (m : W ⟶ W) :
    curlBend c (D ◁ m ≫ κ) = m ≫ curlBend c κ := by
  simp only [curlBend, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

omit [BraidedCategory C] in
/-- The curl of nested cups and caps is the tensor of the curls. -/
theorem curlBend_nest (cX : 𝟙_ C ⟶ X ⊗ DX) (cY : 𝟙_ C ⟶ Y ⊗ DY) (κX : DX ⊗ X ⟶ 𝟙_ C)
    (κY : DY ⊗ Y ⟶ 𝟙_ C) :
    curlBend (nestCup cX cY) (capPair κX κY) = curlBend cX κX ⊗ₘ curlBend cY κY := by
  calc
    _ = 𝟙 _ ⊗≫ cX ▷ (X ⊗ Y) ⊗≫ X ◁ ((cY ▷ (DX ⊗ X)) ≫ ((Y ⊗ DY) ◁ κX)) ▷ Y ⊗≫
        X ◁ Y ◁ κY ⊗≫ 𝟙 _ := by
      simp only [curlBend, nestCup, capPair, comp_whiskerRight, whiskerLeft_comp, monoidalComp]
      monoidal
    _ = 𝟙 _ ⊗≫ cX ▷ (X ⊗ Y) ⊗≫ X ◁ ((𝟙_ C ◁ κX) ≫ (cY ▷ 𝟙_ C)) ▷ Y ⊗≫
        X ◁ Y ◁ κY ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by
      simp only [curlBend, tensorHom_def, comp_whiskerRight, whiskerLeft_comp, monoidalComp]
      monoidal

/-- **The ribbon balance of the curl**: for nested cups and caps, the curl of `X ⊗ Y` is the
double crossing of `X` and `Y` followed by the tensor product of the curls. -/
theorem rightTensorCurl_nest (cX : 𝟙_ C ⟶ X ⊗ DX) (kX : X ⊗ DX ⟶ 𝟙_ C)
    (cY : 𝟙_ C ⟶ Y ⊗ DY) (kY : Y ⊗ DY ⟶ 𝟙_ C) :
    rightTensorCurl (nestCup cX cY) (nestCap kX kY) (β_ (X ⊗ Y) (X ⊗ Y)).hom =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
        (rightTensorCurl cX kX (β_ X X).hom ⊗ₘ rightTensorCurl cY kY (β_ Y Y).hom) := by
  have hX : kX = (β_ X DX).hom ≫ ((β_ X DX).inv ≫ kX) := by simp
  have hY : kY = (β_ Y DY).hom ≫ ((β_ Y DY).inv ≫ kY) := by simp
  have key := braiding_capPair ((β_ X DX).inv ≫ kX) ((β_ Y DY).inv ≫ kY)
  rw [← hX, ← hY] at key
  rw [rightTensorCurl_eq_bend, rightTensorCurl_eq_bend, rightTensorCurl_eq_bend, ← key,
    Iso.inv_hom_id_assoc]
  change curlBend _ _ = _
  rw [curlBend_whiskerLeft, curlBend_nest]
  rfl

section Dagger

variable [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

omit [BraidedCategory C] in
/-- The adjoint of a nested cup is the nested cap of the adjoints. -/
theorem adjoint_nestCup (cX : 𝟙_ C ⟶ X ⊗ DX) (cY : 𝟙_ C ⟶ Y ⊗ DY) :
    d.adjoint (nestCup cX cY) = nestCap (d.adjoint cX) (d.adjoint cY) := by
  have ai : ∀ A B E : C, d.adjoint (α_ A B E).inv = (α_ A B E).hom := fun A B E => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have li : ∀ A : C, d.adjoint (λ_ A).inv = (λ_ A).hom := fun A => by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  simp only [nestCup, nestCap, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, ai, li, Category.assoc]

end Dagger

end SymPlGH.Tensor.Symmetry
