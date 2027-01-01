module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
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
# Transparent pairs of objects in a braided category

Two objects `X`, `Y` of a braided monoidal category are transparent to each other when the double
braiding `β_{X,Y} ≫ β_{Y,X}` is the identity (`Transparent`). The relation is symmetric, closed
under tensor products in either variable and under retracts, and holds with the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- `X` and `Y` are transparent to each other: the double braiding is the identity. -/
def Transparent (X Y : C) : Prop := (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- Transparency of two objects is symmetric. -/
theorem Transparent.symm {X Y : C} (h : Transparent X Y) : Transparent Y X := by
  unfold Transparent at *
  have e : (β_ X Y).hom ≫ ((β_ Y X).hom ≫ (β_ X Y).hom) = (β_ X Y).hom := by
    rw [← Category.assoc, h, Category.id_comp]
  have e' := congrArg (fun f => (β_ X Y).inv ≫ f) e
  simpa only [Iso.inv_hom_id_assoc, Iso.inv_hom_id] using e'

/-- Every object is transparent to the monoidal unit. -/
theorem transparent_unit (X : C) : Transparent X (𝟙_ C) := by
  unfold Transparent
  rw [braiding_tensorUnit_right, braiding_tensorUnit_left]
  simp

/-- An object transparent to `Y` and to `Z` is transparent to `Y ⊗ Z`. -/
theorem Transparent.tensor_right {X Y Z : C} (hY : Transparent X Y) (hZ : Transparent X Z) :
    Transparent X (Y ⊗ Z) := by
  unfold Transparent at *
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, hZ, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, hY, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- If `X` and `Y` are transparent to `Z`, so is `X ⊗ Y`. -/
theorem Transparent.tensor_left {X Y Z : C} (hX : Transparent X Z) (hY : Transparent Y Z) :
    Transparent (X ⊗ Y) Z :=
  ((hX.symm).tensor_right hY.symm).symm

/-- Transparency passes to a retract in the first variable. -/
theorem Transparent.retract_left {X X' Y : C} (i : X' ⟶ X) (r : X ⟶ X') (ri : i ≫ r = 𝟙 X')
    (h : Transparent X Y) : Transparent X' Y := by
  unfold Transparent at *
  have nat : i ▷ Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom = (β_ X' Y).hom ≫ (β_ Y X').hom ≫ i ▷ Y := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right]
  rw [h, Category.comp_id] at nat
  have e := congrArg (fun f => f ≫ r ▷ Y) nat
  simp only [Category.assoc, ← comp_whiskerRight, ri, id_whiskerRight, Category.comp_id] at e
  exact e.symm

/-- Transparency passes to a retract in the second variable. -/
theorem Transparent.retract_right {X Y Y' : C} (i : Y' ⟶ Y) (r : Y ⟶ Y') (ri : i ≫ r = 𝟙 Y')
    (h : Transparent X Y) : Transparent X Y' :=
  (h.symm.retract_left i r ri).symm

end SymPlGH.Evaluation.Frames
