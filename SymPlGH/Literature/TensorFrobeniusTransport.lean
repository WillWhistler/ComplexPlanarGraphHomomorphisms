module

public import Mathlib.CategoryTheory.Monoidal.Functor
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
# Transporting the Frobenius equations

A strong monoidal functor preserves the two bimodule laws, specialness,
and the right counit equation. The same transported coproduct is used in
each equation.
-/

public section

namespace SymPlGH

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)

variable {C D : Type*} [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D]

/-- The laws for the multiplication, coproduct and counit used by the
ordinary Frobenius calculation. -/
structure TensorFrobeniusLaws {X : C}
    (m : X ⊗ X ⟶ X) (d : X ⟶ X ⊗ X) (e : X ⟶ 𝟙_ C) : Prop where
  left : (X ◁ d) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d
  right : (d ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ m) = m ≫ d
  special : d ≫ m = 𝟙 X
  rightCounit : d ≫ (X ◁ e) ≫ (ρ_ X).hom = 𝟙 X

/-- A monoidal functor sends a Frobenius structure to a Frobenius structure on the image. -/
theorem TensorFrobeniusLaws.map (F : C ⥤ D) [F.Monoidal]
    {X : C} {m : X ⊗ X ⟶ X} {d : X ⟶ X ⊗ X} {e : X ⟶ 𝟙_ C}
    (h : TensorFrobeniusLaws m d e) :
    TensorFrobeniusLaws (μ F X X ≫ F.map m) (F.map d ≫ δ F X X) (F.map e ≫ η F) := by
  constructor
  · have h' := congrArg (fun f => μ F X X ≫ F.map f ≫ δ F X X) h.left
    simpa only [Functor.map_comp, Category.assoc, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight] using h'
  · have h' := congrArg (fun f => μ F X X ≫ F.map f ≫ δ F X X) h.right
    simpa only [Functor.map_comp, Category.assoc, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight] using h'
  · simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, h.special,
      Functor.map_id]
  · have h' := congrArg F.map h.rightCounit
    simpa only [Functor.map_comp, Category.assoc, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc, Functor.map_id,
      MonoidalCategory.whiskerLeft_comp] using h'

end SymPlGH
