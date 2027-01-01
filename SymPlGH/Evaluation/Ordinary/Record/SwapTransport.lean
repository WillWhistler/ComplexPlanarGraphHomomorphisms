module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Exchanges transported along inverse pairs

An exchange `σ : L ⊗ A → A ⊗ L` natural against a product `m` of `A` and carrying a unit `un` through stays so after
conjugation by inverse pairs `Lc ⇄ L`, `Ac ⇄ A` (`swap_nat_transport`, `swap_unit_transport`), and the composite
of a cup and two exchanges conjugated letter by letter is the conjugate of the composite (`swap_conj`): the inserted
pairs cancel through the associators.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Lc Ac L A : C} (iL : Lc ⟶ L) (oL : L ⟶ Lc)
  (iA : Ac ⟶ A) (oA : A ⟶ Ac) (hL : iL ≫ oL = 𝟙 Lc) (hL' : oL ≫ iL = 𝟙 L) (hA : iA ≫ oA = 𝟙 Ac)
  (hA' : oA ≫ iA = 𝟙 A) (σ : L ⊗ A ⟶ A ⊗ L) (m : A ⊗ A ⟶ A) (un : 𝟙_ C ⟶ A)

omit [MonoidalCategory C] in
/-- Conjugating the identity by an inverse pair. -/
theorem conj_one {X Y : C} (i : X ⟶ Y) (o : Y ⟶ X) (h : i ≫ o = 𝟙 X) : 𝟙 X = i ≫ 𝟙 Y ≫ o := by
  rw [Category.id_comp, h]

/-- Right whiskering commutes with conjugation by an inverse pair. -/
theorem whiskerRight_conj {X Y X' Y' Z Z' : C} (i : X ⟶ X') (f : X' ⟶ Y') (o : Y' ⟶ Y) (j : Z ⟶ Z') (p : Z' ⟶ Z)
    (hjp : j ≫ p = 𝟙 Z) : (i ≫ f ≫ o) ▷ Z = (i ⊗ₘ j) ≫ (f ▷ Z') ≫ (o ⊗ₘ p) := by
  rw [← tensorHom_id, conj_one j p hjp, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

/-- Left whiskering commutes with conjugation by an inverse pair. -/
theorem whiskerLeft_conj {X Y X' Y' Z Z' : C} (i : X ⟶ X') (f : X' ⟶ Y') (o : Y' ⟶ Y) (j : Z ⟶ Z') (p : Z' ⟶ Z)
    (hjp : j ≫ p = 𝟙 Z) : Z ◁ (i ≫ f ≫ o) = (j ⊗ₘ i) ≫ (Z' ◁ f) ≫ (p ⊗ₘ o) := by
  rw [← id_tensorHom, conj_one j p hjp, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

include hL hL' hA hA' in
/-- Naturality of an exchange for a multiplication transports along inverse pairs. -/
theorem swap_nat_transport
    (hnat : (L ◁ m) ≫ σ = (α_ _ _ _).inv ≫ (σ ▷ A) ≫ (α_ _ _ _).hom ≫ (A ◁ σ) ≫ (α_ _ _ _).inv ≫ (m ▷ L)) :
    (Lc ◁ ((iA ⊗ₘ iA) ≫ m ≫ oA)) ≫ ((iL ⊗ₘ iA) ≫ σ ≫ (oA ⊗ₘ oL)) =
      (α_ _ _ _).inv ≫ (((iL ⊗ₘ iA) ≫ σ ≫ (oA ⊗ₘ oL)) ▷ Ac) ≫ (α_ _ _ _).hom ≫
        (Ac ◁ ((iL ⊗ₘ iA) ≫ σ ≫ (oA ⊗ₘ oL))) ≫ (α_ _ _ _).inv ≫ (((iA ⊗ₘ iA) ≫ m ≫ oA) ▷ Lc) := by
  have e1 : (Lc ◁ ((iA ⊗ₘ iA) ≫ m ≫ oA)) ≫ (iL ⊗ₘ iA) = (iL ⊗ₘ (iA ⊗ₘ iA)) ≫ (L ◁ m) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hA', Category.comp_id,
      Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [← Category.assoc, e1, Category.assoc, reassoc_of% hnat]
  rw [whiskerRight_conj _ _ _ iA oA hA, whiskerLeft_conj _ _ _ iA oA hA, whiskerRight_conj _ _ _ iL oL hL]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, associator_naturality_assoc oA oL oA,
    tensorHom_comp_tensorHom_assoc oA (oL ⊗ₘ oA), tensorHom_comp_tensorHom oL oA, hA', hL', id_tensorHom_id,
    id_tensorHom_id, Category.id_comp, associator_inv_naturality_assoc oA oA oL,
    tensorHom_comp_tensorHom_assoc (oA ⊗ₘ oA) oL, tensorHom_comp_tensorHom oA oA, hA', hL', id_tensorHom_id,
    id_tensorHom_id, Category.id_comp]

include hL hA' in
/-- Naturality of an exchange for a unit transports along inverse pairs. -/
theorem swap_unit_transport (hunit : (ρ_ _).inv ≫ (L ◁ un) ≫ σ = (λ_ _).inv ≫ (un ▷ L)) :
    (ρ_ _).inv ≫ (Lc ◁ (un ≫ oA)) ≫ ((iL ⊗ₘ iA) ≫ σ ≫ (oA ⊗ₘ oL)) = (λ_ _).inv ≫ ((un ≫ oA) ▷ Lc) := by
  have e1 : (Lc ◁ (un ≫ oA)) ≫ (iL ⊗ₘ iA) = (iL ▷ 𝟙_ C) ≫ (L ◁ un) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, hA', Category.comp_id, Category.id_comp,
      tensorHom_def]
  rw [← Category.assoc ((ρ_ _).inv), ← Category.assoc ((ρ_ _).inv ≫ _), Category.assoc ((ρ_ _).inv), e1]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, reassoc_of% hunit, leftUnitor_inv_naturality_assoc, tensorHom_def,
    whisker_exchange_assoc, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hL,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, ← comp_whiskerRight]

include hL hL' in
/-- **A composite of conjugated maps is the conjugate of the composite**, for the exchange built from a cup and two
exchanges. -/
theorem swap_conj {Xc Yc X Y : C} (iX : Xc ⟶ X) (oX : X ⟶ Xc) (iY : Yc ⟶ Y) (oY : Y ⟶ Yc)
    (hX' : oX ≫ iX = 𝟙 X) (hY' : oY ≫ iY = 𝟙 Y) (hX : iX ≫ oX = 𝟙 Xc) (hY : iY ≫ oY = 𝟙 Yc)
    (cup : A ⟶ X ⊗ Y) (ex : L ⊗ X ⟶ X ⊗ L) (ey : L ⊗ Y ⟶ Y ⊗ L) (cap : X ⊗ Y ⟶ A) :
    (Lc ◁ (iA ≫ cup ≫ (oX ⊗ₘ oY))) ≫ (α_ _ _ _).inv ≫ (((iL ⊗ₘ iX) ≫ ex ≫ (oX ⊗ₘ oL)) ▷ Yc) ≫ (α_ _ _ _).hom ≫
        (Xc ◁ ((iL ⊗ₘ iY) ≫ ey ≫ (oY ⊗ₘ oL))) ≫ (α_ _ _ _).inv ≫ (((iX ⊗ₘ iY) ≫ cap ≫ oA) ▷ Lc) =
      (iL ⊗ₘ iA) ≫ ((L ◁ cup) ≫ (α_ _ _ _).inv ≫ (ex ▷ Y) ≫ (α_ _ _ _).hom ≫ (X ◁ ey) ≫ (α_ _ _ _).inv ≫
        (cap ▷ L)) ≫ (oA ⊗ₘ oL) := by
  rw [whiskerLeft_conj _ _ _ iL oL hL, whiskerRight_conj _ _ _ iY oY hY, whiskerLeft_conj _ _ _ iX oX hX,
    whiskerRight_conj _ _ _ iL oL hL]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc oL oX oY, tensorHom_comp_tensorHom_assoc (oL ⊗ₘ oX) oY,
    tensorHom_comp_tensorHom oL oX, hL', hX', hY', id_tensorHom_id, id_tensorHom_id, Category.id_comp,
    associator_naturality_assoc oX oL oY, tensorHom_comp_tensorHom_assoc oX (oL ⊗ₘ oY),
    tensorHom_comp_tensorHom oL oY, hL', hX', hY', id_tensorHom_id, id_tensorHom_id, Category.id_comp,
    associator_inv_naturality_assoc oX oY oL, tensorHom_comp_tensorHom_assoc (oX ⊗ₘ oY) oL,
    tensorHom_comp_tensorHom oX oY, hL', hX', hY', id_tensorHom_id, id_tensorHom_id, Category.id_comp]

end SymPlGH.Evaluation.Ordinary.TypedRecord
