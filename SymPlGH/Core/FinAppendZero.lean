module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Pi.Basic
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
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# Appending zero tuples

Two zero tuples append to the zero tuple (`finAppend_zero_zero`): zero currents on two lists of ports append to zero
currents.
-/

@[expose] public section

namespace SymPlGH

/-- **Zero tuples append to the zero tuple.** -/
theorem finAppend_zero_zero {S : Type*} [Zero S] (n m : ℕ) :
    Fin.append (0 : Fin n → S) (0 : Fin m → S) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

end SymPlGH
