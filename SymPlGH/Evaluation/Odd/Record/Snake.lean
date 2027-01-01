module

public import SymPlGH.Evaluation.Odd.Record.Datum

/-!
# The snake identities of the cups and caps of a record datum

Lemma 13.25 (the duality of a letter and its dual, positive bends), Lemma 15.24 (with the positive matrix trace or its
known rescaling to the special product).

`RecordDatum.Snake R`: the cup `[] → [a, a^v]` and the cap `[a^v, a] → []` of every letter satisfy the two
snake identities in letter coordinates. The laws of the datum do not contain them; without them the
action of neutral states (`RecordDatum.act`, which ends with the nested cap) can vanish identically.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **The snake identities** of the cups and caps (normalized bends). -/
structure Snake (R : RecordDatum L) : Prop where
  snake_left : ∀ a (x x' : Fin (R.letterDim a)),
    ∑ y : Fin (R.letterDim (R.dual a)), R.cup a (x, (y, ())) () * R.cap a () (y, (x', ())) =
      if x = x' then 1 else 0
  snake_right : ∀ a (y y' : Fin (R.letterDim (R.dual a))),
    ∑ x : Fin (R.letterDim a), R.cap a () (y, (x, ())) * R.cup a (x, (y', ())) () =
      if y = y' then 1 else 0

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
