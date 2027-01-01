module

public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Indexed structural maps in a matrix envelope

A bijection on summand addresses accompanies a map at each selected
entry. Composition and tensor compare the chosen addresses directly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MatrixEnvelope

open CategoryTheory MonoidalCategory Limits
open scoped Classical

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Preadditive C]

/-- Send each summand to exactly its assigned target summand. -/
def route {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i)) : X ⟶ Y :=
  fun i j => if h : e i = j then f i ≫ eqToHom (congrArg Y.X h) else 0

/-- The route along `e` has the map `f i` at entry `(i, e i)`. -/
@[simp]
theorem route_apply {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i)) (i : X.ι) :
    route e f i (e i) = f i := by simp only [route, dite_true, eqToHom_refl, Category.comp_id]

/-- The route along `e` vanishes at entries `(i, j)` with `j ≠ e i`. -/
theorem route_apply_other {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i))
    (i : X.ι) (j : Y.ι) (different : e i ≠ j) : route e f i j = 0 := dite_eq_right different

/-- Composing a route with a morphism selects the row `e i` of the morphism. -/
@[simp]
theorem route_comp {X Y Z : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i))
    (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) : (route e f ≫ g) i k = f i ≫ g (e i) k := by
  rw [Mat_.comp_apply, Finset.sum_eq_single (e i), route_apply]
  · intro j _ hj
    rw [route_apply_other e f _ _ (Ne.symm hj), zero_comp]
  · simp

/-- Composing a morphism with a route applies the routed map to the column. -/
@[simp]
theorem comp_route {X Y Z : Mat_ C} (e : Y.ι ≃ Z.ι) (g : ∀ j, Y.X j ⟶ Z.X (e j))
    (f : X ⟶ Y) (i : X.ι) (j : Y.ι) : (f ≫ route e g) i (e j) = f i j ≫ g j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j, route_apply]
  · intro k _ hk
    rw [route_apply_other e g _ _ (fun same => hk (e.injective same)), comp_zero]
  · simp

/-- The route along the identity with identity maps is the identity. -/
@[simp]
theorem route_refl (X : Mat_ C) : route (Equiv.refl X.ι) (fun i => 𝟙 (X.X i)) = 𝟙 X := by
  apply Mat_.hom_ext
  intro i j
  by_cases h : i = j
  · subst j
    rw [Mat_.id_apply_self]
    exact route_apply (Equiv.refl X.ι) _ i
  · rw [Mat_.id_apply_of_ne X i j h]
    exact route_apply_other (Equiv.refl X.ι) _ i j h

/-- Routes compose along the composite bijection. -/
theorem route_trans {X Y Z : Mat_ C} (e : X.ι ≃ Y.ι) (r : Y.ι ≃ Z.ι)
    (f : ∀ i, X.X i ⟶ Y.X (e i)) (g : ∀ j, Y.X j ⟶ Z.X (r j)) :
    route e f ≫ route r g = route (e.trans r) (fun i => f i ≫ g (e i)) := by
  apply Mat_.hom_ext
  intro i k
  rw [route_comp]
  by_cases h : r (e i) = k
  · subst k
    rw [route_apply]
    exact (route_apply (e.trans r) (fun i => f i ≫ g (e i)) i).symm
  · rw [route_apply_other r g (e i) k h, comp_zero]
    exact (route_apply_other (e.trans r) _ i k h).symm

/-- A bijective route with an isomorphism on each moved summand. -/
def routeIso {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ≅ Y.X (e i)) : X ≅ Y where
  hom := route e (fun i => (f i).hom)
  inv := route e.symm (fun j => eqToHom (congrArg Y.X (e.apply_symm_apply j).symm) ≫
    (f (e.symm j)).inv)
  hom_inv_id := by
    apply Mat_.hom_ext
    intro i k
    obtain ⟨j,rfl⟩ := e.symm.surjective k
    rw [comp_route]
    by_cases h : e i = j
    · subst j
      rw [route_apply]
      have eq (k : X.ι) (same : k = i) (he : e i = e k) :
          (f i).hom ≫ eqToHom (congrArg Y.X he) ≫ (f k).inv = (𝟙 X : Mat_.Hom X X) i k := by
        subst k
        rw [eqToHom_refl, Category.id_comp, Iso.hom_inv_id, Mat_.id_apply_self]
      exact eq (e.symm (e i)) (e.symm_apply_apply i) (e.apply_symm_apply (e i)).symm
    · rw [route_apply_other e _ i _ h, zero_comp, Mat_.id_apply_of_ne]
      exact fun same => h ((e.symm_apply_eq.mp same.symm).symm)
  inv_hom_id := by
    apply Mat_.hom_ext
    intro i k
    obtain ⟨j,rfl⟩ := e.surjective k
    rw [comp_route]
    by_cases h : e.symm i = j
    · subst j
      rw [route_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id, Mat_.id_apply]
      rw [dite_eq_left (e.apply_symm_apply i).symm]
    · rw [route_apply_other e.symm _ i _ h, zero_comp, Mat_.id_apply_of_ne]
      exact fun same => h (e.symm_apply_eq.mpr same)

variable [MonoidalCategory C]

/-- Preserve both summand addresses in the ordered external tensor. -/
abbrev tensorObj (X Y : Mat_ C) : Mat_ C := ⟨X.ι × Y.ι, fun i => X.X i.1 ⊗ Y.X i.2⟩

/-- Tensor each pair of matrix entries at the paired addresses. -/
def tensorHom {X Y Z W : Mat_ C} (f : X ⟶ Y) (g : Z ⟶ W) : tensorObj X Z ⟶ tensorObj Y W :=
  fun i j => f i.1 j.1 ⊗ₘ g i.2 j.2

variable [MonoidalPreadditive C]

/-- The tensor product of two routes is the route along the product bijection. -/
theorem tensorHom_route {X Y Z W : Mat_ C} (e : X.ι ≃ Y.ι) (r : Z.ι ≃ W.ι)
    (f : ∀ i, X.X i ⟶ Y.X (e i)) (g : ∀ i, Z.X i ⟶ W.X (r i)) :
    tensorHom (route e f) (route r g) = route (X := tensorObj X Z) (Y := tensorObj Y W)
      (e.prodCongr r) (fun (i : X.ι × Z.ι) => f i.1 ⊗ₘ g i.2) := by
  apply Mat_.hom_ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases h : e i = j
  · subst j
    by_cases s : r k = l
    · subst l
      change route e f i (e i) ⊗ₘ route r g k (r k) = _
      rw [route_apply, route_apply]
      exact (route_apply (X := tensorObj X Z) (Y := tensorObj Y W)
        (e.prodCongr r) (fun j => f j.1 ⊗ₘ g j.2) (i,k)).symm
    · change route e f i (e i) ⊗ₘ route r g k l = _
      rw [route_apply_other r g _ _ s, MonoidalPreadditive.tensor_zero]
      exact (route_apply_other (X := tensorObj X Z) (Y := tensorObj Y W) (e.prodCongr r)
        (fun j => f j.1 ⊗ₘ g j.2) (i,k) (e i,l) (fun eq => s (congrArg Prod.snd eq))).symm
  · change route e f i j ⊗ₘ route r g k l = _
    rw [route_apply_other e f _ _ h, MonoidalPreadditive.zero_tensor]
    exact (route_apply_other (X := tensorObj X Z) (Y := tensorObj Y W) (e.prodCongr r)
      (fun j => f j.1 ⊗ₘ g j.2) (i,k) (j,l) (fun eq => h (congrArg Prod.fst eq))).symm

/-- The tensor product of morphisms is compatible with composition. -/
theorem tensorHom_comp {X Y Z U V W : Mat_ C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : U ⟶ V) (q : V ⟶ W) :
    tensorHom (f ≫ g) (p ≫ q) = tensorHom f p ≫ tensorHom g q := by
  apply Mat_.hom_ext
  rintro ⟨x,u⟩ ⟨z,w⟩
  change (∑ y : Y.ι, f x y ≫ g y z) ⊗ₘ (∑ v : V.ι, p u v ≫ q v w) =
    ∑ i : Y.ι × V.ι, (f x i.1 ⊗ₘ p u i.2) ≫ (g i.1 z ⊗ₘ q i.2 w)
  rw [Fintype.sum_prod_type, CategoryTheory.sum_tensor]
  simp_rw [CategoryTheory.tensor_sum, tensorHom_comp_tensorHom]

end SymPlGH.MatrixEnvelope
