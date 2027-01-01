module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import SymPlGH.Util.SharedFacts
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The factorial is primitive recursive

`primrec_factorial`: `n ↦ n!` is the primitive recursion `0! = 1`, `(n + 1)! = (n + 1) · n!`. The bounds of the
decision procedure use it for the reference dimension `k = q!` of the even and the ordinary branches.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm

open Primrec

/-- The factorial function is primitive recursive. -/
alias primrec_factorial := SymPlGH.Shared.primrec_factorial

end SymPlGH.Algorithm
