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
# Laws of actions carried through mutually inverse maps of the letters

See Lemma 17.27.

At the cut every map of a letter is read between the inclusion of the range of the letter and the projection onto it,
which are mutually inverse. A law of a split, a product, a right action or a left action carries to the maps read in
the ranges (`conj_tail`, `conj_mid`, `conj_head`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map beside an identity, read in the ranges. -/
theorem conj_whiskerRight {x y a x' y' a' : C} (ix : x' ⟶ x) (oy : y ⟶ y') (ia : a' ⟶ a) (oa : a ⟶ a')
    (ha' : ia ≫ oa = 𝟙 a') (f : x ⟶ y) : ((ix ≫ f ≫ oy) ▷ a') = (ix ⊗ₘ ia) ≫ (f ▷ a) ≫ (oy ⊗ₘ oa) := by
  rw [← tensorHom_id f a, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ha',
    tensorHom_id]

/-- An identity beside a map, read in the ranges. -/
theorem conj_whiskerLeft {x y a x' y' a' : C} (ix : x' ⟶ x) (oy : y ⟶ y') (ia : a' ⟶ a) (oa : a ⟶ a')
    (ha' : ia ≫ oa = 𝟙 a') (f : x ⟶ y) : (a' ◁ (ix ≫ f ≫ oy)) = (ia ⊗ₘ ix) ≫ (a ◁ f) ≫ (oa ⊗ₘ oy) := by
  rw [← id_tensorHom a f, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ha',
    id_tensorHom]

/-- **A coupon from one letter to two carrying a right action to the action on its last output, read in the
ranges.** -/
theorem conj_tail12 {n x z y n' x' z' y' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ix : x' ⟶ x) (ox : x ⟶ x')
    (oz : z ⟶ z') (iy : y' ⟶ y) (oy : y ⟶ y') (hn : on ≫ in_ = 𝟙 n) (hn' : in_ ≫ on = 𝟙 n')
    (hx : ox ≫ ix = 𝟙 x) (hy : oy ≫ iy = 𝟙 y) (g : x ⟶ z ⊗ y) (rx : x ⊗ n ⟶ x) (ry : y ⊗ n ⟶ y)
    (h : (g ▷ n) ≫ (α_ _ _ _).hom ≫ (z ◁ ry) = rx ≫ g) :
    ((ix ≫ g ≫ (oz ⊗ₘ oy)) ▷ n') ≫ (α_ _ _ _).hom ≫ (z' ◁ ((iy ⊗ₘ in_) ≫ ry ≫ oy)) =
      ((ix ⊗ₘ in_) ≫ rx ≫ ox) ≫ ix ≫ g ≫ (oz ⊗ₘ oy) := by
  have e2 : ((oz ⊗ₘ oy) ⊗ₘ on) ≫ (α_ _ _ _).hom ≫ (z' ◁ ((iy ⊗ₘ in_) ≫ ry ≫ oy)) =
      (α_ _ _ _).hom ≫ (z ◁ ry) ≫ (oz ⊗ₘ oy) := by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      ← Category.assoc, tensorHom_comp_tensorHom, hy, hn, tensorHom_id, id_whiskerRight, Category.id_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [conj_whiskerRight ix (oz ⊗ₘ oy) in_ on hn', Category.assoc, Category.assoc, e2, reassoc_of% h]
  simp only [Category.assoc, reassoc_of% hx]

/-- **An adjoint coupon from two letters to one balanced on its inputs, read in the ranges.** -/
theorem conj_mid12 {n x z y n' x' z' y' : C} (in_ : n' ⟶ n) (ox : x ⟶ x') (iz : z' ⟶ z) (oz : z ⟶ z')
    (iy : y' ⟶ y) (oy : y ⟶ y') (hz : oz ≫ iz = 𝟙 z) (hy : oy ≫ iy = 𝟙 y) (hy' : iy ≫ oy = 𝟙 y')
    (rz : z ⊗ n ⟶ z) (ly : n ⊗ y ⟶ y) (ga : z ⊗ y ⟶ x) (h : (α_ _ _ _).inv ≫ (rz ▷ y) ≫ ga = (z ◁ ly) ≫ ga) :
    (α_ _ _ _).inv ≫ (((iz ⊗ₘ in_) ≫ rz ≫ oz) ▷ y') ≫ ((iz ⊗ₘ iy) ≫ ga ≫ ox) =
      (z' ◁ ((in_ ⊗ₘ iy) ≫ ly ≫ oy)) ≫ ((iz ⊗ₘ iy) ≫ ga ≫ ox) := by
  have e1 : (((iz ⊗ₘ in_) ≫ rz ≫ oz) ▷ y') ≫ (iz ⊗ₘ iy) = ((iz ⊗ₘ in_) ⊗ₘ iy) ≫ (rz ▷ y) := by
    rw [conj_whiskerRight (iz ⊗ₘ in_) oz iy oy hy', Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hz,
      hy, tensorHom_id, id_whiskerRight, Category.comp_id]
  have e2 : (z' ◁ ((in_ ⊗ₘ iy) ≫ ly ≫ oy)) ≫ (iz ⊗ₘ iy) = (iz ⊗ₘ (in_ ⊗ₘ iy)) ≫ (z ◁ ly) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hy,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [reassoc_of% e1, ← associator_inv_naturality_assoc, reassoc_of% h, reassoc_of% e2]

/-- **A coupon from one letter to two carrying a left action to the action on its first output, read in the
ranges.** -/
theorem conj_head12 {n x z y n' x' z' y' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ix : x' ⟶ x) (ox : x ⟶ x')
    (iz : z' ⟶ z) (oz : z ⟶ z') (iy : y' ⟶ y) (oy : y ⟶ y') (hn : on ≫ in_ = 𝟙 n) (hn' : in_ ≫ on = 𝟙 n')
    (hx : ox ≫ ix = 𝟙 x) (hz : oz ≫ iz = 𝟙 z) (hy : oy ≫ iy = 𝟙 y) (hy' : iy ≫ oy = 𝟙 y')
    (g : x ⟶ z ⊗ y) (lx : n ⊗ x ⟶ x) (lz : n ⊗ z ⟶ z) (h : (n ◁ g) ≫ (α_ _ _ _).inv ≫ (lz ▷ y) = lx ≫ g) :
    (n' ◁ (ix ≫ g ≫ (oz ⊗ₘ oy))) ≫ (α_ _ _ _).inv ≫ (((in_ ⊗ₘ iz) ≫ lz ≫ oz) ▷ y') =
      ((in_ ⊗ₘ ix) ≫ lx ≫ ox) ≫ ix ≫ g ≫ (oz ⊗ₘ oy) := by
  have e : (on ⊗ₘ (oz ⊗ₘ oy)) ≫ (α_ _ _ _).inv ≫ ((in_ ⊗ₘ iz) ⊗ₘ iy) = (α_ _ _ _).inv := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hn, hz, hy]
    simp
  rw [conj_whiskerLeft ix (oz ⊗ₘ oy) in_ on hn', conj_whiskerRight (in_ ⊗ₘ iz) oz iy oy hy']
  simp only [Category.assoc]
  rw [reassoc_of% e, reassoc_of% h, reassoc_of% hx]

/-- **The contraction of a cup with a cap, read in the ranges.** -/
theorem conj_contract {a x y a' x' y' : C} (ia : a' ⟶ a) (ix : x' ⟶ x) (ox : x ⟶ x') (iy : y' ⟶ y) (oy : y ⟶ y')
    (hx : ox ≫ ix = 𝟙 x) (hx' : ix ≫ ox = 𝟙 x') (hy : oy ≫ iy = 𝟙 y) (g : a ⟶ x ⊗ y) (k : y ⊗ x ⟶ 𝟙_ C) :
    ((ia ≫ g ≫ (ox ⊗ₘ oy)) ▷ x') ≫ (α_ _ _ _).hom ≫ (x' ◁ ((iy ⊗ₘ ix) ≫ k)) ≫ (ρ_ x').hom =
      (ia ⊗ₘ ix) ≫ ((g ▷ x) ≫ (α_ _ _ _).hom ≫ (x ◁ k) ≫ (ρ_ x).hom) ≫ ox := by
  have e : ((ox ⊗ₘ oy) ⊗ₘ ox) ≫ (α_ _ _ _).hom ≫ (x' ◁ ((iy ⊗ₘ ix) ≫ k)) ≫ (ρ_ x').hom =
      (α_ _ _ _).hom ≫ (x ◁ k) ≫ (ρ_ x).hom ≫ ox := by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      ← Category.assoc (oy ⊗ₘ ox), tensorHom_comp_tensorHom, hy, hx, tensorHom_id, id_whiskerRight,
      Category.id_comp, tensorHom_def', Category.assoc, rightUnitor_naturality]
  rw [conj_whiskerRight ia (ox ⊗ₘ oy) ix ox hx' g]
  simp only [Category.assoc]
  rw [e]

/-- **A coupon from two letters to one carrying a left action to the action on its output, read in the ranges.** -/
theorem conj_head21 {n x z y n' x' z' y' : C} (in_ : n' ⟶ n) (ix : x' ⟶ x) (ox : x ⟶ x')
    (iz : z' ⟶ z) (oz : z ⟶ z') (iy : y' ⟶ y) (oy : y ⟶ y') (hx : ox ≫ ix = 𝟙 x) (hz : oz ≫ iz = 𝟙 z)
    (hy : oy ≫ iy = 𝟙 y) (hy' : iy ≫ oy = 𝟙 y') (lz : n ⊗ z ⟶ z) (lx : n ⊗ x ⟶ x) (k : z ⊗ y ⟶ x)
    (h : (α_ _ _ _).inv ≫ (lz ▷ y) ≫ k = (n ◁ k) ≫ lx) :
    (α_ _ _ _).inv ≫ (((in_ ⊗ₘ iz) ≫ lz ≫ oz) ▷ y') ≫ ((iz ⊗ₘ iy) ≫ k ≫ ox) =
      (n' ◁ ((iz ⊗ₘ iy) ≫ k ≫ ox)) ≫ ((in_ ⊗ₘ ix) ≫ lx ≫ ox) := by
  have e1 : (((in_ ⊗ₘ iz) ≫ lz ≫ oz) ▷ y') ≫ (iz ⊗ₘ iy) = ((in_ ⊗ₘ iz) ⊗ₘ iy) ≫ (lz ▷ y) := by
    rw [conj_whiskerRight (in_ ⊗ₘ iz) oz iy oy hy', Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hz,
      hy, tensorHom_id, id_whiskerRight, Category.comp_id]
  have e2 : (n' ◁ ((iz ⊗ₘ iy) ≫ k ≫ ox)) ≫ (in_ ⊗ₘ ix) = (in_ ⊗ₘ (iz ⊗ₘ iy)) ≫ (n ◁ k) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hx,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [reassoc_of% e1, ← associator_inv_naturality_assoc, reassoc_of% h, reassoc_of% e2]

/-- **A coupon from two letters to one carrying a right action to the action on its output, read in the ranges.** -/
theorem conj_tail21 {n x z y n' x' z' y' : C} (in_ : n' ⟶ n) (on : n ⟶ n') (ix : x' ⟶ x) (ox : x ⟶ x')
    (iz : z' ⟶ z) (iy : y' ⟶ y) (oy : y ⟶ y') (hn : on ≫ in_ = 𝟙 n) (hn' : in_ ≫ on = 𝟙 n')
    (hx : ox ≫ ix = 𝟙 x) (hy : oy ≫ iy = 𝟙 y) (ry : y ⊗ n ⟶ y) (rx : x ⊗ n ⟶ x) (k : z ⊗ y ⟶ x)
    (h : (α_ _ _ _).hom ≫ (z ◁ ry) ≫ k = (k ▷ n) ≫ rx) :
    (α_ _ _ _).hom ≫ (z' ◁ ((iy ⊗ₘ in_) ≫ ry ≫ oy)) ≫ ((iz ⊗ₘ iy) ≫ k ≫ ox) =
      (((iz ⊗ₘ iy) ≫ k ≫ ox) ▷ n') ≫ ((ix ⊗ₘ in_) ≫ rx ≫ ox) := by
  have e1 : (z' ◁ ((iy ⊗ₘ in_) ≫ ry ≫ oy)) ≫ (iz ⊗ₘ iy) = (iz ⊗ₘ (iy ⊗ₘ in_)) ≫ (z ◁ ry) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, Category.assoc, hy,
      Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (((iz ⊗ₘ iy) ≫ k ≫ ox) ▷ n') ≫ (ix ⊗ₘ in_) = ((iz ⊗ₘ iy) ⊗ₘ in_) ≫ (k ▷ n) := by
    rw [conj_whiskerRight (iz ⊗ₘ iy) ox in_ on hn', Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hx,
      hn, tensorHom_id, id_whiskerRight, Category.comp_id]
  rw [reassoc_of% e1, ← associator_naturality_assoc, reassoc_of% h, reassoc_of% e2]

end SymPlGH.Evaluation.Ordinary.TypedRecord
