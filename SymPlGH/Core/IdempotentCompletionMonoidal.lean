module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Monoidal.Category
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
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Tensor products in the idempotent completion

Tensoring the two idempotents gives the projector on the tensor
product. The structural isomorphisms of the base commute with those
idempotents by naturality, and hence restrict to the tensor summands.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C]

/-- Restrict a morphism that intertwines the two given idempotents. -/
def cornerHom {X Y : Karoubi C} (f : X.X ⟶ Y.X) (balance : X.p ≫ f = f ≫ Y.p) :
    X ⟶ Y :=
  ⟨X.p ≫ f, by
    simp only [Category.assoc]
    rw [← balance]
    simp only [← Category.assoc, X.idem]⟩

/-- The underlying map of the corner morphism of `f` is `p ≫ f`. -/
@[simp]
theorem cornerHom_f {X Y : Karoubi C} (f : X.X ⟶ Y.X)
    (balance : X.p ≫ f = f ≫ Y.p) : (cornerHom f balance).f = X.p ≫ f :=
  rfl

/-- The corner morphism of the identity is the identity. -/
@[simp]
theorem cornerHom_id (X : Karoubi C) :
    cornerHom (𝟙 X.X) (by simp : X.p ≫ 𝟙 X.X = 𝟙 X.X ≫ X.p) = 𝟙 X :=
  Karoubi.hom_ext _ _ (Category.comp_id _)

/-- Corner morphisms compose as their underlying maps. -/
theorem cornerHom_comp {X Y Z : Karoubi C} {f : X.X ⟶ Y.X} {g : Y.X ⟶ Z.X}
    (first : X.p ≫ f = f ≫ Y.p) (second : Y.p ≫ g = g ≫ Z.p) :
    cornerHom f first ≫ cornerHom g second = cornerHom (f ≫ g) (by
      rw [← Category.assoc X.p, first, Category.assoc f, second, Category.assoc f]) := by
  apply Karoubi.hom_ext
  have step : f ≫ Y.p ≫ g = X.p ≫ f ≫ g := by
    simpa only [Category.assoc] using congrArg (fun p => p ≫ g) first.symm
  simp only [Karoubi.comp_f, cornerHom_f, Category.assoc, step, ← Category.assoc X.p X.p, X.idem]

/-- Composing with a corner morphism on the right composes the underlying maps. -/
theorem comp_cornerHom_f {X Y Z : Karoubi C} (f : X ⟶ Y) (g : Y.X ⟶ Z.X)
    (balance : Y.p ≫ g = g ≫ Z.p) : (f ≫ cornerHom g balance).f = f.f ≫ g :=
  Karoubi.comp_p_assoc f g

/-- Composing a corner morphism on the left composes the underlying maps. -/
theorem cornerHom_comp_f {X Y Z : Karoubi C} (f : X.X ⟶ Y.X) (g : Y ⟶ Z)
    (balance : X.p ≫ f = f ≫ Y.p) : (cornerHom f balance ≫ g).f = f ≫ g.f := by
  rw [Karoubi.comp_f, cornerHom_f, balance, Category.assoc, Karoubi.p_comp]

theorem inv_intertwines {X Y : Karoubi C} (e : X.X ≅ Y.X)
    (balance : X.p ≫ e.hom = e.hom ≫ Y.p) : Y.p ≫ e.inv = e.inv ≫ X.p := by
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, balance, Iso.inv_hom_id_assoc]

/-- Restrict an isomorphism that intertwines the two idempotents. -/
def cornerIso {X Y : Karoubi C} (e : X.X ≅ Y.X)
    (balance : X.p ≫ e.hom = e.hom ≫ Y.p) : X ≅ Y where
  hom := cornerHom e.hom balance
  inv := cornerHom e.inv (inv_intertwines e balance)
  hom_inv_id := by
    rw [cornerHom_comp]
    exact Karoubi.hom_ext _ _ (by simp)
  inv_hom_id := by
    rw [cornerHom_comp]
    exact Karoubi.hom_ext _ _ (by simp)

/-- The underlying morphism of the corner isomorphism of `e` is `X.p ≫ e.hom`. -/
@[simp]
theorem cornerIso_hom_f {X Y : Karoubi C} (e : X.X ≅ Y.X)
    (balance : X.p ≫ e.hom = e.hom ≫ Y.p) : (cornerIso e balance).hom.f = X.p ≫ e.hom :=
  rfl

variable [MonoidalCategory C]

/-- Tensor the underlying objects and their idempotents. -/
@[reducible]
def tensorObj (X Y : Karoubi C) : Karoubi C :=
  ⟨X.X ⊗ Y.X, X.p ⊗ₘ Y.p, by rw [tensorHom_comp_tensorHom, X.idem, Y.idem]⟩

/-- Tensor the underlying maps in their two corners. -/
def tensorHom {X Y Z W : Karoubi C} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorObj X Z ⟶ tensorObj Y W :=
  ⟨f.f ⊗ₘ g.f, by
    change (X.p ⊗ₘ Z.p) ≫ (f.f ⊗ₘ g.f) ≫ (Y.p ⊗ₘ W.p) = _
    simp only [tensorHom_comp_tensorHom, Karoubi.comp_p, Karoubi.p_comp]⟩

/-- The underlying map of a tensor product of morphisms in the completion is the tensor product of
    the underlying maps. -/
@[simp]
theorem tensorHom_f {X Y Z W : Karoubi C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (tensorHom f g).f = f.f ⊗ₘ g.f := rfl

theorem tensorHom_cornerHom_id {X Y : Karoubi C} {f : X.X ⟶ Y.X}
    (first : X.p ≫ f = f ≫ Y.p) (Z : Karoubi C) :
    tensorHom (cornerHom f first) (𝟙 Z) =
      cornerHom (X := tensorObj X Z) (Y := tensorObj Y Z) (f ▷ Z.X) (by
        change (X.p ⊗ₘ Z.p) ≫ (f ▷ Z.X) = (f ▷ Z.X) ≫ (Y.p ⊗ₘ Z.p)
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, first, Category.comp_id, Category.id_comp]) := by
  apply Karoubi.hom_ext
  simp only [tensorHom_f, cornerHom_f, Karoubi.id_f, tensorObj]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

theorem tensorHom_id_cornerHom {X Y : Karoubi C} {f : X.X ⟶ Y.X}
    (first : X.p ≫ f = f ≫ Y.p) (Z : Karoubi C) :
    tensorHom (𝟙 Z) (cornerHom f first) =
      cornerHom (X := tensorObj Z X) (Y := tensorObj Z Y) (Z.X ◁ f) (by
        change (Z.p ⊗ₘ X.p) ≫ (Z.X ◁ f) = (Z.X ◁ f) ≫ (Z.p ⊗ₘ Y.p)
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, first, Category.comp_id, Category.id_comp]) := by
  apply Karoubi.hom_ext
  simp only [tensorHom_f, cornerHom_f, Karoubi.id_f, tensorObj]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- The unsplit tensor unit of the base category. -/
@[reducible]
def tensorUnit : Karoubi C := (toKaroubi C).obj (𝟙_ C)

/-- The base associator restricted to the three idempotents. -/
def associator (X Y Z : Karoubi C) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  cornerIso (α_ X.X Y.X Z.X) (associator_naturality X.p Y.p Z.p)

/-- The base left unitor restricted to the remaining idempotent. -/
def leftUnitor (X : Karoubi C) : tensorObj tensorUnit X ≅ X :=
  cornerIso (λ_ X.X) (by
    change (𝟙 (𝟙_ C) ⊗ₘ X.p) ≫ (λ_ X.X).hom = (λ_ X.X).hom ≫ X.p
    simpa only [id_tensorHom] using leftUnitor_naturality X.p)

/-- The base right unitor restricted to the remaining idempotent. -/
def rightUnitor (X : Karoubi C) : tensorObj X tensorUnit ≅ X :=
  cornerIso (ρ_ X.X) (by
    change (X.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X.X).hom = (ρ_ X.X).hom ≫ X.p
    simpa only [tensorHom_id] using rightUnitor_naturality X.p)

theorem IdempotentCompletionMonoidal.associator_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Karoubi C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    tensorHom (tensorHom f g) h ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ tensorHom f (tensorHom g h) := by
  apply Karoubi.hom_ext
  simp only [associator, cornerIso, comp_cornerHom_f, cornerHom_comp_f, tensorHom_f]
  exact associator_naturality f.f g.f h.f
open IdempotentCompletionMonoidal

theorem IdempotentCompletionMonoidal.leftUnitor_natural {X Y : Karoubi C} (f : X ⟶ Y) :
    tensorHom (𝟙 tensorUnit) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  apply Karoubi.hom_ext
  simp only [leftUnitor, cornerIso, comp_cornerHom_f, cornerHom_comp_f, tensorHom_f,
    Karoubi.id_f, tensorUnit, toKaroubi_obj_p]
  simpa only [← id_tensorHom] using leftUnitor_naturality f.f

theorem IdempotentCompletionMonoidal.rightUnitor_natural {X Y : Karoubi C} (f : X ⟶ Y) :
    tensorHom f (𝟙 tensorUnit) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  apply Karoubi.hom_ext
  simp only [rightUnitor, cornerIso, comp_cornerHom_f, cornerHom_comp_f, tensorHom_f,
    Karoubi.id_f, tensorUnit, toKaroubi_obj_p]
  simpa only [← tensorHom_id] using rightUnitor_naturality f.f

/-- The tensor data of the Karoubi envelope induced by the base. -/
@[instance_reducible]
def monoidalStruct : MonoidalCategoryStruct (Karoubi C) where
  tensorObj := tensorObj
  whiskerLeft := fun X {_ _} f => tensorHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The associator and unit equations of the base restrict to the
corresponding idempotent corners. -/
@[instance_reducible]
def monoidal : MonoidalCategory (Karoubi C) :=
  letI := monoidalStruct (C := C)
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ =>
      Karoubi.hom_ext _ _ (tensorHom_comp_tensorHom f₁.f f₂.f g₁.f g₂.f))
    (associator_naturality := associator_natural)
    (leftUnitor_naturality := leftUnitor_natural)
    (rightUnitor_naturality := rightUnitor_natural)
    (pentagon := fun W X Y Z => by
      change tensorHom (associator W X Y).hom (𝟙 Z) ≫
          (associator W (tensorObj X Y) Z).hom ≫ tensorHom (𝟙 W) (associator X Y Z).hom =
        (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom
      simp only [associator, cornerIso, tensorHom_cornerHom_id, tensorHom_id_cornerHom]
      simp only [cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, pentagon])
    (triangle := fun X Y => by
      change (associator X tensorUnit Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
        tensorHom (rightUnitor X).hom (𝟙 Y)
      simp only [associator, leftUnitor, rightUnitor, cornerIso, tensorHom_cornerHom_id, tensorHom_id_cornerHom]
      simp only [cornerHom_comp]
      apply Karoubi.hom_ext
      simp only [cornerHom_f, tensorUnit, toKaroubi_obj_X, triangle])

end SymPlGH.IdempotentCompletion
