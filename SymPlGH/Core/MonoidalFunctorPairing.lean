module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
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
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The image of an exact pairing under a monoidal functor

The cup and cap use the given unit and tensor isomorphisms. Their
snake equations are the images of the two original snake equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory CategoryTheory.ExactPairing MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- Apply a monoidal functor to an exact pairing while retaining its
specified coevaluation and evaluation. -/
@[instance_reducible]
def monoidalImagePairing (A B : C) [ExactPairing A B] :
    ExactPairing (F.obj A) (F.obj B) where
  coevaluation' := ε F ≫ F.map (η_ A B) ≫ δ F A B
  evaluation' := μ F B A ≫ F.map (ε_ A B) ≫ η F
  coevaluation_evaluation' := by
    have mapped := congrArg (fun f =>
      F.obj B ◁ ε F ≫ μ F B (𝟙_ C) ≫ F.map f ≫ δ F (𝟙_ C) B ≫ η F ▷ F.obj B)
      (coevaluation_evaluation A B)
    simpa only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
      map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc,
      whiskerLeft_μ_δ_assoc, whiskerRight_μ_δ_assoc, whiskerLeft_ε_η_assoc,
      whiskerRight_ε_η, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
      using mapped
  evaluation_coevaluation' := by
    have mapped := congrArg (fun f =>
      ε F ▷ F.obj A ≫ μ F (𝟙_ C) A ≫ F.map f ≫ δ F A (𝟙_ C) ≫ F.obj A ◁ η F)
      (evaluation_coevaluation A B)
    simpa only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator,
      map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc,
      whiskerRight_μ_δ_assoc, whiskerLeft_μ_δ_assoc, whiskerRight_ε_η_assoc,
      whiskerLeft_ε_η, Category.comp_id, comp_whiskerRight, whiskerLeft_comp]
      using mapped

end SymPlGH
