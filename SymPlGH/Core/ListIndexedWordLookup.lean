module

public import Mathlib.Data.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Recovering labels from an indexed word

An element known to occur in a finite key list is read at its first
position in a value word of the same length. For a word obtained by
mapping a label function over the keys, lookup returns that label.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Read a value word at the first occurrence of a known key. -/
def indexedWordLookup {A B : Type} [DecidableEq A]
    (keys : List A) (key : A) (hmem : key ∈ keys)
    (word : List B) (hlength : word.length = keys.length) : B :=
  word.get ⟨keys.idxOf key, by
    rw [hlength]
    exact List.idxOf_lt_length_iff.mpr hmem⟩

end SymPlGH.Core
