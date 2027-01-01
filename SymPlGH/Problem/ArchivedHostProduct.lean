module

public import SymPlGH.Core.HostProductPassage
public import SymPlGH.Core.Native.NativeFringeGroupedWordProgram
public import SymPlGH.Problem.BoundHostDirectory
public import SymPlGH.Problem.Record.RecordFixedTree

/-!
# Read the physical factors of a saved host product

One archived leaf records a physical decoder occurrence and the
handle of its compressed old input. The ordered visits charge the
physical subtree once, even when several inputs share a word node.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- A physical occurrence index, its shore, and its saved word handle. -/
abbrev ArchivedHostFringe := ℕ × (Bool × ℕ)

/-- An open product has only its literal leaves, the multiplicative
identity where used, and ordered binary products. -/
abbrev ArchivedHostFactors := FixedRecordTree Unit (Option ArchivedHostFringe) Empty Unit

namespace ArchivedHostFactors

/-- The physical fringe occurrences read from left to right. -/
def fringes : ArchivedHostFactors → List ArchivedHostFringe
  | .leaf tag _ => tag.toList
  | .unary impossible _ _ => impossible.elim
  | .binary _ _ left right => fringes left ++ fringes right

variable {C : Type*} [Monoid C]

/-- Evaluate the literal host product at the given input values. -/
def value (read : ArchivedHostFringe → C) : ArchivedHostFactors → C
  | .leaf tag _ => tag.elim 1 read
  | .unary impossible _ _ => impossible.elim
  | .binary _ _ left right => value read left * value read right

end ArchivedHostFactors

/-- The stored product at one owner address. Every physical leaf
is used once and reads the same bound occurrence from the directory. -/
structure ArchivedHostProduct (storage : HostOccurrenceStorage) where
  inputWord : ℕ
  factors : ArchivedHostFactors
  oneUse : (factors.fringes.map Prod.fst).Nodup
  reads : ∀ leaf ∈ factors.fringes, storage.1.read leaf.1 = some leaf.2

namespace ArchivedHostProduct

variable {storage : HostOccurrenceStorage}

/-- The whole old passage address is reused at each visited leaf.
The visits do not expose the contents of any old word. -/
def visits (recipe : ArchivedHostProduct storage) (whole : ℕ) : List (ℕ × ArchivedHostFringe) :=
  recipe.factors.fringes.map (whole, ·)

variable {K C X : Type*} [Semiring K] [Semiring C] [Module K C] [Fintype X] [DecidableEq X]
  {A : Bool → Type*} (j : (side : Bool) → A side → C)

end ArchivedHostProduct

end SymPlGH.Record
