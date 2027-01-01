module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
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
# The scalars of a monoidal category commute

The endomorphisms of the tensor unit commute (Eckmann–Hilton): the two tensor unitors identify their composition with
the two orders of tensoring, which agree by interchange (`MonoidalUnit.scalar_comp_comm`).
-/

@[expose] public section

namespace SymPlGH.MonoidalUnit

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

local notation "U" => 𝟙_ C

/-- Scalars commute by interchange at the tensor unit. -/
theorem scalar_comp_comm (a b : (U) ⟶ (U)) : a ≫ b = b ≫ a := by
  let l := (λ_ (U)).hom
  have slideLeft (f : (U) ⟶ (U)) : (U) ◁ f ≫ l = l ≫ f :=
    leftUnitor_naturality f
  have slideRight (f : (U) ⟶ (U)) : f ▷ (U) ≫ l = l ≫ f := by
    unfold l
    rw [unitors_equal, rightUnitor_naturality]
  apply (cancel_epi l).mp
  calc
    _ = (l ≫ a) ≫ b := (Category.assoc ..).symm
    _ = ((a ▷ (U)) ≫ l) ≫ b := congrArg (· ≫ b) (slideRight a).symm
    _ = (a ▷ (U)) ≫ (U) ◁ b ≫ l := by rw [Category.assoc, slideLeft]
    _ = (U) ◁ b ≫ (a ▷ (U)) ≫ l := (whisker_exchange_assoc a b l).symm
    _ = _ := by rw [slideRight, ← Category.assoc, slideLeft, Category.assoc]

end SymPlGH.MonoidalUnit
