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
# The right curl of a crossing

Insert a cup after the input strand, cross the two object strands, and close the last two
positions with a cap (`rightTensorCurl`). A monoidal functor carries the curl to the curl of the
transported cup, cap and crossing (`map_rightTensorCurl`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)

universe u v w z

/-- Insert the cup after the input strand, cross the two object
strands, and close the last two positions with the cap. -/
def rightTensorCurl {C : Type u} [Category.{v} C] [MonoidalCategory C] {X D : C}
    (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C) (crossing : X ⊗ X ⟶ X ⊗ X) : X ⟶ X :=
  (ρ_ X).inv ≫ (X ◁ cup) ≫ (α_ X X D).inv ≫ (crossing ▷ D) ≫
    (α_ X X D).hom ≫ (X ◁ cap) ≫ (ρ_ X).hom

/-- A monoidal functor sends the right curl of a crossing to the right curl of the image. -/
theorem map_rightTensorCurl {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {E : Type w} [Category.{z} E] [MonoidalCategory E]
    (H : C ⥤ E) [H.Monoidal] {X D : C}
    (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C) (crossing : X ⊗ X ⟶ X ⊗ X) :
    H.map (rightTensorCurl cup cap crossing) =
      rightTensorCurl (ε H ≫ H.map cup ≫ δ H X D) (μ H X D ≫ H.map cap ≫ η H)
        (μ H X X ≫ H.map crossing ≫ δ H X X) := by
  simp only [rightTensorCurl, H.map_comp, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]

end SymPlGH
