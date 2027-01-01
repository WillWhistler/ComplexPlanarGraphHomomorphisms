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
# The tensor product of a list of objects

The tensor product of the factors `B i` over a list of indices, folded to the right with the
unit object as seed. This is the iterated tensor product used for words of labels.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory MonoidalCategory

universe v u w

variable {D : Type u} {ι : Type w}

/-- The tensor product of the factors `B i` over a list of indices, folded to the right with
the unit object as seed. -/
def listTensor [Category.{v} D] [MonoidalCategory D] (B : ι → D) : List ι → D
  | [] => 𝟙_ D
  | i :: l => B i ⊗ listTensor B l

/-- The tensor product over the empty list is the unit. -/
@[simp] theorem listTensor_nil [Category.{v} D] [MonoidalCategory D] (B : ι → D) :
    listTensor B [] = 𝟙_ D := rfl

/-- The tensor product over a list with a new head. -/
@[simp] theorem listTensor_cons [Category.{v} D] [MonoidalCategory D] (B : ι → D) (i : ι) (l : List ι) :
    listTensor B (i :: l) = B i ⊗ listTensor B l := rfl

end SymPlGH
