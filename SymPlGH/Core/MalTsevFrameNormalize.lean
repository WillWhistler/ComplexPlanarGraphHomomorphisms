module

public import SymPlGH.Core.MalTsevCoPrefixTransport
public import SymPlGH.Core.MalTsevWitnessFrame
public import Mathlib.Tactic

/-!
# Normalizing a pairwise Mal'tsev frame

The semantic `MalTsevFrame` interface stores pairwise shared-prefix
witnesses. A witness table needs one coherent earlier prefix across an
entire co-prefix class. Under a supplied Mal'tsev operation preserving
the relation, the class relation is transitive. We choose its least
value as a canonical root, fix one frame anchor at that root, and
transport every value to the anchor's prefix.

This is a semantic finite construction. A source-paid machine for
selecting the root, anchor and physical frame pair is separate.
-/

@[expose] public section

namespace SymPlGH.Core

variable {D : Type*} [Fintype D] [LinearOrder D] {n : ℕ}

/-- A value is observed in the full relation at this coordinate. -/
def ObservedAt (relation : (Fin n → D) → Prop)
    (index : Fin n) (value : D) : Prop :=
  ∃ tuple, relation tuple ∧ tuple index = value

end SymPlGH.Core
