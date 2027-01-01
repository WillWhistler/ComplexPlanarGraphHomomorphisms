module

public import Mathlib.Data.List.Nodup
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Subwords separated by a noncrossing chord

In a duplicate-free ordered port word with all its mates, a chord
separates its interior from its exterior. Each of the two subwords
is again closed under the same mate involution.
-/

@[expose] public section

namespace SymPlGH.Source

open scoped List

variable {P : Type*}

/-- All mates of the indicated ports also occur in the word. -/
def ChordWordClosed (mate : P → P) (word : List P) : Prop :=
  ∀ p ∈ word, mate p ∈ word

/-- Two mate pairs cannot alternate in the displayed order. -/
def ChordWordNoncrossing (mate : P → P) (word : List P) : Prop :=
  ∀ a b, ¬ [a,b,mate a,mate b] <+ word

/-- Sublists of noncrossing chord words are noncrossing. -/
theorem ChordWordNoncrossing.sublist {mate : P → P} {word sub : List P}
    (h : ChordWordNoncrossing mate word) (hle : sub <+ word) :
    ChordWordNoncrossing mate sub :=
  fun a b alt => h a b (alt.trans hle)

end SymPlGH.Source
