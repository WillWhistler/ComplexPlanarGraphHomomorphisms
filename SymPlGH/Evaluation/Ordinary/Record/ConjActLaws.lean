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
# The laws of actions read through isomorphisms

See Lemma 17.27.

When letters are read through inclusions and projections inverse to each other, an action, a product and a unit read
through them satisfy the associativity laws, the mutual associativity and the unit laws whenever the original maps do
(`conj_act_assoc`, `conj_act_assocR`, `conj_act_assocLR`, `conj_act_unitL`, `conj_act_unitR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `(f ⊗ g) ≫ (q ◁ k) = f ⊗ (g ≫ k)`. -/
@[reassoc]
theorem tensorHom_comp_whiskerLeft' {p q r s t : C} (f : p ⟶ q) (g : r ⟶ s) (k : s ⟶ t) :
    (f ⊗ₘ g) ≫ (q ◁ k) = f ⊗ₘ (g ≫ k) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- `(f ⊗ g) ≫ (k ▷ s) = (f ≫ k) ⊗ g`. -/
@[reassoc]
theorem tensorHom_comp_whiskerRight' {p q r s t : C} (f : p ⟶ q) (g : r ⟶ s) (k : q ⟶ t) :
    (f ⊗ₘ g) ≫ (k ▷ s) = (f ≫ k) ⊗ₘ g := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- `(p ◁ k) ≫ (f ⊗ g) = f ⊗ (k ≫ g)`. -/
@[reassoc]
theorem whiskerLeft_comp_tensorHom' {p q r s t : C} (k : r ⟶ s) (f : p ⟶ q) (g : s ⟶ t) :
    (p ◁ k) ≫ (f ⊗ₘ g) = f ⊗ₘ (k ≫ g) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- `(k ▷ s) ≫ (f ⊗ g) = (k ≫ f) ⊗ g`. -/
@[reassoc]
theorem whiskerRight_comp_tensorHom' {p q r s t : C} (k : p ⟶ q) (f : q ⟶ r) (g : s ⟶ t) :
    (k ▷ s) ≫ (f ⊗ₘ g) = (k ≫ f) ⊗ₘ g := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

variable {a x a' x' : C} (ia : a' ⟶ a) (oa : a ⟶ a') (ix : x' ⟶ x) (ox : x ⟶ x')
  (hoa : oa ≫ ia = 𝟙 a) (hox : ox ≫ ix = 𝟙 x)

include hox in
/-- Conjugated left whiskering through a tensor product of isomorphisms. -/
theorem conj_whiskerLeft_tensor {b b' y z : C} (ib : b' ⟶ b) (g : y ⟶ z) (k : z ⟶ x) :
    (b' ◁ (g ≫ k ≫ ox)) ≫ (ib ⊗ₘ ix) = (ib ⊗ₘ (g ≫ k)) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hox,
    Category.comp_id]

include hoa in
/-- Conjugated right whiskering through a tensor product of isomorphisms. -/
theorem conj_whiskerRight_tensor {b b' y z : C} (ib : b' ⟶ b) (g : y ⟶ z) (k : z ⟶ a) :
    ((g ≫ k ≫ oa) ▷ b') ≫ (ia ⊗ₘ ib) = ((g ≫ k) ⊗ₘ ib) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hoa,
    Category.comp_id]

include hoa in
/-- Conjugated right whiskering through a tensor product of isomorphisms, one-sided form. -/
theorem conj_whiskerRight_tensor₁ {b b' y : C} (ib : b' ⟶ b) (g : y ⟶ a) :
    ((g ≫ oa) ▷ b') ≫ (ia ⊗ₘ ib) = (g ⊗ₘ ib) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, hoa, Category.comp_id]

include hoa hox in
/-- **A left action read through isomorphisms is associative.** -/
theorem conj_act_assoc (m : a ⊗ a ⟶ a) (l : a ⊗ x ⟶ x)
    (h : (a ◁ l) ≫ l = (α_ _ _ _).inv ≫ (m ▷ x) ≫ l) :
    (a' ◁ ((ia ⊗ₘ ix) ≫ l ≫ ox)) ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) =
      (α_ _ _ _).inv ≫ (((ia ⊗ₘ ia) ≫ m ≫ oa) ▷ x') ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) := by
  have hL : (a' ◁ ((ia ⊗ₘ ix) ≫ l ≫ ox)) ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) =
      (ia ⊗ₘ (ia ⊗ₘ ix)) ≫ (a ◁ l) ≫ l ≫ ox := by
    rw [reassoc_of% (conj_whiskerLeft_tensor ix ox hox ia (ia ⊗ₘ ix) l),
      ← tensorHom_comp_whiskerLeft'_assoc]
  have hR : (α_ _ _ _).inv ≫ (((ia ⊗ₘ ia) ≫ m ≫ oa) ▷ x') ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) =
      (ia ⊗ₘ (ia ⊗ₘ ix)) ≫ (α_ _ _ _).inv ≫ (m ▷ x) ≫ l ≫ ox := by
    rw [reassoc_of% (conj_whiskerRight_tensor ia oa hoa ix (ia ⊗ₘ ia) m),
      ← tensorHom_comp_whiskerRight'_assoc, associator_inv_naturality_assoc]
  rw [hL, hR, reassoc_of% h]

include hoa hox in
/-- **A right action read through isomorphisms is associative.** -/
theorem conj_act_assocR (m : a ⊗ a ⟶ a) (r : x ⊗ a ⟶ x)
    (h : (r ▷ a) ≫ r = (α_ _ _ _).hom ≫ (x ◁ m) ≫ r) :
    (((ix ⊗ₘ ia) ≫ r ≫ ox) ▷ a') ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) =
      (α_ _ _ _).hom ≫ (x' ◁ ((ia ⊗ₘ ia) ≫ m ≫ oa)) ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) := by
  have hL : (((ix ⊗ₘ ia) ≫ r ≫ ox) ▷ a') ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) =
      ((ix ⊗ₘ ia) ⊗ₘ ia) ≫ (r ▷ a) ≫ r ≫ ox := by
    rw [reassoc_of% (conj_whiskerRight_tensor ix ox hox ia (ix ⊗ₘ ia) r),
      ← tensorHom_comp_whiskerRight'_assoc]
  have hR : (α_ _ _ _).hom ≫ (x' ◁ ((ia ⊗ₘ ia) ≫ m ≫ oa)) ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) =
      ((ix ⊗ₘ ia) ⊗ₘ ia) ≫ (α_ _ _ _).hom ≫ (x ◁ m) ≫ r ≫ ox := by
    rw [reassoc_of% (conj_whiskerLeft_tensor ia oa hoa ix (ia ⊗ₘ ia) m),
      ← tensorHom_comp_whiskerLeft'_assoc, associator_naturality_assoc]
  rw [hL, hR, reassoc_of% h]

include hox in
/-- **A left and a right action read through isomorphisms are associative with each other.** -/
theorem conj_act_assocLR (l : a ⊗ x ⟶ x) (r : x ⊗ a ⟶ x)
    (h : (α_ _ _ _).hom ≫ (a ◁ r) ≫ l = (l ▷ a) ≫ r) :
    (α_ _ _ _).hom ≫ (a' ◁ ((ix ⊗ₘ ia) ≫ r ≫ ox)) ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) =
      (((ia ⊗ₘ ix) ≫ l ≫ ox) ▷ a') ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) := by
  have hL : (α_ _ _ _).hom ≫ (a' ◁ ((ix ⊗ₘ ia) ≫ r ≫ ox)) ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) =
      ((ia ⊗ₘ ix) ⊗ₘ ia) ≫ (α_ _ _ _).hom ≫ (a ◁ r) ≫ l ≫ ox := by
    rw [reassoc_of% (conj_whiskerLeft_tensor ix ox hox ia (ix ⊗ₘ ia) r),
      ← tensorHom_comp_whiskerLeft'_assoc, associator_naturality_assoc]
  have hR : (((ia ⊗ₘ ix) ≫ l ≫ ox) ▷ a') ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) =
      ((ia ⊗ₘ ix) ⊗ₘ ia) ≫ (l ▷ a) ≫ r ≫ ox := by
    rw [reassoc_of% (conj_whiskerRight_tensor ix ox hox ia (ia ⊗ₘ ix) l),
      ← tensorHom_comp_whiskerRight'_assoc]
  rw [hL, hR, reassoc_of% h]

include hoa in
/-- **The unit read through isomorphisms acts on the left by the projection read through them.** -/
theorem conj_act_unitL (e : 𝟙_ C ⟶ a) (l : a ⊗ x ⟶ x) (p : x ⟶ x)
    (h : (e ▷ x) ≫ l = (λ_ _).hom ≫ p) :
    ((e ≫ oa) ▷ x') ≫ ((ia ⊗ₘ ix) ≫ l ≫ ox) = (λ_ _).hom ≫ (ix ≫ p ≫ ox) := by
  rw [reassoc_of% (conj_whiskerRight_tensor₁ ia oa hoa ix e),
    show (e ⊗ₘ ix) = (𝟙_ C ◁ ix) ≫ (e ▷ x) by rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id], Category.assoc, reassoc_of% h, leftUnitor_naturality_assoc]

include hoa in
/-- **The unit read through isomorphisms acts on the right by the projection read through them.** -/
theorem conj_act_unitR (e : 𝟙_ C ⟶ a) (r : x ⊗ a ⟶ x) (p : x ⟶ x)
    (h : (x ◁ e) ≫ r = (ρ_ _).hom ≫ p) :
    (x' ◁ (e ≫ oa)) ≫ ((ix ⊗ₘ ia) ≫ r ≫ ox) = (ρ_ _).hom ≫ (ix ≫ p ≫ ox) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc, hoa, Category.comp_id,
    show (ix ⊗ₘ e) = (ix ▷ 𝟙_ C) ≫ (x ◁ e) by rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id], Category.assoc, reassoc_of% h, rightUnitor_naturality_assoc]

end SymPlGH.Evaluation.Ordinary.TypedRecord
