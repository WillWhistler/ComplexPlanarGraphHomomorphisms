module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Quotient.Linear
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
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Descending a monoidal structure through a category congruence

When the relation is preserved by both whiskerings, the same tensor and
coherence maps define a monoidal structure on the category quotient.
-/

@[expose] public section

namespace CategoryTheory.Quotient

open MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (r : HomRel C)

/-- A relation preserved by left and right tensoring. -/
class WhiskerStable : Prop where
  left : ∀ (W : C) {X Y : C} {f g : X ⟶ Y}, r f g → r (W ◁ f) (W ◁ g)
  right : ∀ (W : C) {X Y : C} {f g : X ⟶ Y}, r f g → r (f ▷ W) (g ▷ W)

local notation "q" => functor r

section Construct

variable (stable : WhiskerStable r)

omit [MonoidalCategory C] in
theorem functor_obj_as (X : C) : ((q).obj X).as = X := rfl

def leftWhiskerMap (W : Quotient r) {X Y : Quotient r} (f : X ⟶ Y) :
    (q).obj (W.as ⊗ X.as) ⟶ (q).obj (W.as ⊗ Y.as) :=
  (lift r (tensorLeft W.as ⋙ q) fun _ _ _ _ h => Quotient.sound r (stable.left W.as h)).map f

def rightWhiskerMap {X Y : Quotient r} (f : X ⟶ Y) (W : Quotient r) :
    (q).obj (X.as ⊗ W.as) ⟶ (q).obj (Y.as ⊗ W.as) :=
  (lift r (tensorRight W.as ⋙ q) fun _ _ _ _ h => Quotient.sound r (stable.right W.as h)).map f

theorem leftWhiskerMap_map (W : Quotient r) {X Y : C} (f : X ⟶ Y) :
    leftWhiskerMap r stable W ((q).map f) = (q).map (W.as ◁ f) := rfl

theorem rightWhiskerMap_map {X Y : C} (f : X ⟶ Y) (W : Quotient r) :
    rightWhiskerMap r stable ((q).map f) W = (q).map (f ▷ W.as) := rfl

def tensorHomMap {X Y U V : Quotient r} (f : X ⟶ Y) (g : U ⟶ V) :
    (q).obj (X.as ⊗ U.as) ⟶ (q).obj (Y.as ⊗ V.as) :=
  rightWhiskerMap r stable f U ≫ leftWhiskerMap r stable Y g

theorem tensorHomMap_map {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    tensorHomMap r stable ((q).map f) ((q).map g) = (q).map (f ⊗ₘ g) := by
  simp only [tensorHomMap, leftWhiskerMap_map, rightWhiskerMap_map, functor_obj_as,
    ← (q).map_comp, tensorHom_def]

omit [MonoidalCategory C] in
theorem MonoidalCategoryQuotient.exists_map_eq {X Y : Quotient r} (f : X ⟶ Y) :
    ∃ g : X.as ⟶ Y.as, (q).map g = f :=
  (q).map_surjective f
open MonoidalCategoryQuotient

/-- The monoidal structure on the quotient by a tensor-stable relation. -/
@[instance_reducible]
def monoidalOfWhiskerStable : MonoidalCategory (Quotient r) where
  tensorObj X Y := (q).obj (X.as ⊗ Y.as)
  tensorHom := tensorHomMap r stable
  whiskerLeft X _ _ f := leftWhiskerMap r stable X f
  whiskerRight f X := rightWhiskerMap r stable f X
  tensorUnit := (q).obj (𝟙_ C)
  associator X Y Z := (q).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (q).mapIso (λ_ X.as)
  rightUnitor X := (q).mapIso (ρ_ X.as)
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change tensorHomMap r stable ((q).map (𝟙 X.as)) ((q).map (𝟙 Y.as)) = (q).map (𝟙 (X.as ⊗ Y.as))
    rw [tensorHomMap_map, id_tensorHom_id]
  tensorHom_comp_tensorHom := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂
    obtain ⟨f₁, rfl⟩ := exists_map_eq r f₁
    obtain ⟨f₂, rfl⟩ := exists_map_eq r f₂
    obtain ⟨g₁, rfl⟩ := exists_map_eq r g₁
    obtain ⟨g₂, rfl⟩ := exists_map_eq r g₂
    simp only [tensorHomMap_map, ← Functor.map_comp, tensorHom_comp_tensorHom]
  whiskerLeft_id X Y := by
    change leftWhiskerMap r stable X ((q).map (𝟙 Y.as)) = (q).map (𝟙 (X.as ⊗ Y.as))
    rw [leftWhiskerMap_map, whiskerLeft_id]
  id_whiskerRight X Y := by
    change rightWhiskerMap r stable ((q).map (𝟙 X.as)) Y = (q).map (𝟙 (X.as ⊗ Y.as))
    rw [rightWhiskerMap_map, id_whiskerRight]
  associator_naturality := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
    obtain ⟨f₁, rfl⟩ := exists_map_eq r f₁
    obtain ⟨f₂, rfl⟩ := exists_map_eq r f₂
    obtain ⟨f₃, rfl⟩ := exists_map_eq r f₃
    simp only [tensorHomMap_map, Functor.mapIso_hom, ← Functor.map_comp, associator_naturality]
  leftUnitor_naturality := by
    intro X Y f
    obtain ⟨f, rfl⟩ := exists_map_eq r f
    simp only [leftWhiskerMap_map, Functor.mapIso_hom, ← Functor.map_comp, functor_obj_as, leftUnitor_naturality]
  rightUnitor_naturality := by
    intro X Y f
    obtain ⟨f, rfl⟩ := exists_map_eq r f
    simp only [rightWhiskerMap_map, Functor.mapIso_hom, ← Functor.map_comp, functor_obj_as, rightUnitor_naturality]
  pentagon W X Y Z := by
    simp only [Functor.mapIso_hom, rightWhiskerMap_map, leftWhiskerMap_map, ← Functor.map_comp, functor_obj_as, pentagon]
  triangle X Y := by
    simp only [Functor.mapIso_hom, rightWhiskerMap_map, leftWhiskerMap_map, ← Functor.map_comp, functor_obj_as, triangle]

end Construct

variable [stable : WhiskerStable r]

local instance : MonoidalCategory (Quotient r) := monoidalOfWhiskerStable r stable

/-- The quotient functor preserves tensor products of objects. -/
@[simp]
theorem quotient_tensorObj (X Y : C) : (q).obj X ⊗ (q).obj Y = (q).obj (X ⊗ Y) := rfl

/-- The quotient functor preserves the unit. -/
@[simp]
theorem quotient_tensorUnit : 𝟙_ (Quotient r) = (q).obj (𝟙_ C) := rfl

/-- The quotient functor commutes with left whiskering. -/
@[simp]
theorem quotient_whiskerLeft_map (W : C) {X Y : C} (f : X ⟶ Y) :
    (q).obj W ◁ (q).map f = (q).map (W ◁ f) := rfl

/-- The quotient functor commutes with right whiskering. -/
@[simp]
theorem quotient_map_whiskerRight {X Y : C} (f : X ⟶ Y) (W : C) :
    (q).map f ▷ (q).obj W = (q).map (f ▷ W) := rfl

/-- The quotient functor commutes with tensor products of morphisms. -/
@[simp]
theorem quotient_map_tensorHom {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    (q).map f ⊗ₘ (q).map g = (q).map (f ⊗ₘ g) := tensorHomMap_map r stable f g

/-- The quotient functor preserves the associator. -/
@[simp]
theorem quotient_associator (W X Y : C) :
    α_ ((q).obj W) ((q).obj X) ((q).obj Y) = (q).mapIso (α_ W X Y) := rfl

/-- The quotient functor preserves the left unitor. -/
@[simp]
theorem quotient_leftUnitor (X : C) : λ_ ((q).obj X) = (q).mapIso (λ_ X) := rfl

/-- The quotient functor preserves the right unitor. -/
@[simp]
theorem quotient_rightUnitor (X : C) : ρ_ ((q).obj X) = (q).mapIso (ρ_ X) := rfl

/-- The quotient projection is strong monoidal with identity comparison maps. -/
@[instance_reducible]
def functorMonoidalOfWhiskerStable : (q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by
        intro X Y f Z
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, quotient_map_whiskerRight]
      μIso_hom_natural_right := by
        intro X Y Z f
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, quotient_whiskerLeft_map]
      associativity := by
        intro X Y Z
        simp only [Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id,
          quotient_associator, Functor.mapIso_hom]
      left_unitality := by
        intro X
        simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, quotient_leftUnitor, Functor.mapIso_hom]
      right_unitality := by
        intro X
        simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp, quotient_rightUnitor, Functor.mapIso_hom] }

section Linear

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive (Quotient r)] [(functor r).Additive]

/-- The quotient by a whisker-stable congruence is monoidal preadditive. -/
theorem monoidal_preadditive_of_whisker_stable : MonoidalPreadditive (Quotient r) where
  whiskerLeft_zero := by
    intro X Y Z
    change leftWhiskerMap r stable X (0 : (q).obj Y.as ⟶ (q).obj Z.as) = 0
    rw [← (q).map_zero, leftWhiskerMap_map, MonoidalPreadditive.whiskerLeft_zero, (q).map_zero]
  zero_whiskerRight := by
    intro X Y Z
    change rightWhiskerMap r stable (0 : (q).obj Y.as ⟶ (q).obj Z.as) X = 0
    rw [← (q).map_zero, rightWhiskerMap_map, MonoidalPreadditive.zero_whiskerRight, (q).map_zero]
  whiskerLeft_add := by
    intro X Y Z f g
    obtain ⟨f, rfl⟩ := MonoidalCategoryQuotient.exists_map_eq r f
    obtain ⟨g, rfl⟩ := MonoidalCategoryQuotient.exists_map_eq r g
    change leftWhiskerMap r stable X ((q).map f + (q).map g) =
      leftWhiskerMap r stable X ((q).map f) + leftWhiskerMap r stable X ((q).map g)
    simp only [← (q).map_add, leftWhiskerMap_map, MonoidalPreadditive.whiskerLeft_add]
  add_whiskerRight := by
    intro X Y Z f g
    obtain ⟨f, rfl⟩ := MonoidalCategoryQuotient.exists_map_eq r f
    obtain ⟨g, rfl⟩ := MonoidalCategoryQuotient.exists_map_eq r g
    change rightWhiskerMap r stable ((q).map f + (q).map g) X =
      rightWhiskerMap r stable ((q).map f) X + rightWhiskerMap r stable ((q).map g) X
    simp only [← (q).map_add, rightWhiskerMap_map, MonoidalPreadditive.add_whiskerRight]

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
  [Linear R (Quotient r)] [(functor r).Linear R]

local instance : MonoidalPreadditive (Quotient r) := monoidal_preadditive_of_whisker_stable r

/-- The quotient by a whisker-stable congruence is monoidal linear. -/
theorem monoidal_linear_of_whisker_stable : MonoidalLinear R (Quotient r) where
  whiskerLeft_smul := by
    intro X Y Z c f
    obtain ⟨f, rfl⟩ := MonoidalCategoryQuotient.exists_map_eq r f
    change leftWhiskerMap r stable X (c • (q).map f) = c • leftWhiskerMap r stable X ((q).map f)
    simp only [← (q).map_smul, leftWhiskerMap_map, MonoidalLinear.whiskerLeft_smul]
  smul_whiskerRight := by
    intro c X Y f Z
    obtain ⟨f, rfl⟩ := MonoidalCategoryQuotient.exists_map_eq r f
    change rightWhiskerMap r stable (c • (q).map f) Z = c • rightWhiskerMap r stable ((q).map f) Z
    simp only [← (q).map_smul, rightWhiskerMap_map, MonoidalLinear.smul_whiskerRight]

end Linear

end CategoryTheory.Quotient
