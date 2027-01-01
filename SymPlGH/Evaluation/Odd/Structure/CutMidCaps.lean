module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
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
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# A cut of the outer letters passes the middle caps of two blocks (Lemma 15.16)

Lemma 15.16 (the middle caps of two blocks).

For the middle caps `M` of two blocks `(A B)(A B)` (the letters 4-5, then 3-6), the cut `ℓ` of the region between the
letters of each pair `A B` by an idempotent closed arrow passes `M`: after the cut of all eight letters, `M` followed by
the cut of its four letters is `M` (`cut_midCaps`). The cuts of the letters 1-2 and 7-8 commute with the caps of the
letters 3-6 (`midK_natural`), and the cut is idempotent (`midK_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The middle caps `K` of the inner letters are natural in the outer pair words. -/
theorem midK_natural {T : C} (K : T ⊗ T ⟶ 𝟙_ C) (f g : T ⟶ T) :
    ((f ⊗ₘ 𝟙 T) ⊗ₘ (𝟙 T ⊗ₘ g)) ≫ (α_ T T (T ⊗ T)).hom ≫
        (𝟙 T ⊗ₘ ((α_ T T T).inv ≫ (K ⊗ₘ 𝟙 T) ≫ (λ_ T).hom)) =
      ((α_ T T (T ⊗ T)).hom ≫ (𝟙 T ⊗ₘ ((α_ T T T).inv ≫ (K ⊗ₘ 𝟙 T) ≫ (λ_ T).hom))) ≫ (f ⊗ₘ g) := by
  rw [associator_naturality_assoc, tensorHom_comp_tensorHom, Category.assoc, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]
  congr 2
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, id_tensorHom_id,
    Category.id_comp, Category.assoc]
  rw [show K ⊗ₘ g = (K ⊗ₘ 𝟙 T) ≫ (𝟙 (𝟙_ C) ⊗ₘ g) by rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]]
  simp only [Category.assoc, id_tensorHom, leftUnitor_naturality]

/-- An idempotent on the pair words passes the middle caps after it acts on all of them. -/
theorem midK_cut {T : C} (K : T ⊗ T ⟶ 𝟙_ C) (l : T ⟶ T) (hl : l ≫ l = l) :
    ((l ⊗ₘ l) ⊗ₘ (l ⊗ₘ l)) ≫ ((α_ T T (T ⊗ T)).hom ≫
        (𝟙 T ⊗ₘ ((α_ T T T).inv ≫ (K ⊗ₘ 𝟙 T) ≫ (λ_ T).hom))) ≫ (l ⊗ₘ l) =
      ((l ⊗ₘ l) ⊗ₘ (l ⊗ₘ l)) ≫ ((α_ T T (T ⊗ T)).hom ≫
        (𝟙 T ⊗ₘ ((α_ T T T).inv ≫ (K ⊗ₘ 𝟙 T) ≫ (λ_ T).hom))) := by
  rw [← midK_natural K l l, ← Category.assoc]
  simp only [tensorHom_comp_tensorHom, hl, Category.comp_id]

variable {A B : C} (P : 𝟙_ C ⟶ 𝟙_ C) (K₁ : B ⊗ A ⟶ 𝟙_ C) (K₂ : A ⊗ B ⟶ 𝟙_ C)

set_option hygiene false in
local notation "ℓ" => (𝟙 A ⊗ₘ (P ⊗ₘ 𝟙 B))

set_option hygiene false in
local notation "Ĉ" => ((ℓ ⊗ₘ ℓ) ⊗ₘ 𝟙 (𝟙_ C))

set_option hygiene false in
local notation "ℓT" => (A ◁ ((λ_ B).inv ≫ (P ▷ B) ≫ (λ_ B).hom))

set_option hygiene false in
local notation "NK" => ((α_ A B (A ⊗ B)).hom ≫ (A ◁ (α_ B A B).inv) ≫ (A ◁ (K₁ ▷ B)) ≫ (A ◁ (λ_ B).hom) ≫ K₂)

set_option hygiene false in
local notation "MK" => ((α_ (A ⊗ B) (A ⊗ B) ((A ⊗ B) ⊗ (A ⊗ B))).hom ≫
        (𝟙 (A ⊗ B) ⊗ₘ ((α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).inv ≫ (NK ⊗ₘ 𝟙 (A ⊗ B)) ≫ (λ_ (A ⊗ B)).hom)))

/-- **The cut of the region of each pair passes the middle caps of two blocks.** -/
theorem cut_midCaps (hP : P ≫ P = P) :
    (Ĉ ⊗ₘ Ĉ) ⊗≫ (𝟙 ((A ⊗ B) ⊗ A) ⊗ₘ (K₁ ⊗ₘ 𝟙 (B ⊗ (A ⊗ B)))) ⊗≫ (𝟙 (A ⊗ B) ⊗ₘ (K₂ ⊗ₘ 𝟙 (A ⊗ B))) ⊗≫ Ĉ =
      (Ĉ ⊗ₘ Ĉ) ⊗≫ (𝟙 ((A ⊗ B) ⊗ A) ⊗ₘ (K₁ ⊗ₘ 𝟙 (B ⊗ (A ⊗ B)))) ⊗≫ (𝟙 (A ⊗ B) ⊗ₘ (K₂ ⊗ₘ 𝟙 (A ⊗ B))) ⊗≫
        𝟙 (((A ⊗ (𝟙_ C ⊗ B)) ⊗ (A ⊗ (𝟙_ C ⊗ B))) ⊗ 𝟙_ C) := by
  have hl : ℓT ≫ ℓT = ℓT := by
    rw [← whiskerLeft_comp]
    congr 1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hP]
  have key := midK_cut NK ℓT hl
  calc _ = 𝟙 _ ⊗≫ (((ℓT ⊗ₘ ℓT) ⊗ₘ (ℓT ⊗ₘ ℓT)) ≫ MK ≫ (ℓT ⊗ₘ ℓT)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (((ℓT ⊗ₘ ℓT) ⊗ₘ (ℓT ⊗ₘ ℓT)) ≫ MK) ⊗≫ 𝟙 _ := by rw [key]
    _ = _ := by monoidal

end SymPlGH.Evaluation.Odd.Structure
