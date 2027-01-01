module

public import SymPlGH.Core.Finite.FiniteTensor
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Contracting the marked exterior wire groups

At a fixed original colouring the two arms of a negative edge
read fixed class colours. Every remaining closed face contracts
its own ordered matrix-unit word. The selected boundary is not
summed in this step.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH
open scoped BigOperators
open Classical

/-- Internal wires of the exterior have one label per oriented
negative edge arm and per occurrence of each other face. -/
abbrev CheckerboardExteriorWires (Edge Face : Type) (width : Face → ℕ) :=
  (Edge ⊕ Edge) ⊕ (Σ f, Fin (width f))

variable {K : Type} [CommSemiring K] {d : ℕ} {Edge Face : Type} [Fintype Edge] [Fintype Face]

end SymPlGH.Record
