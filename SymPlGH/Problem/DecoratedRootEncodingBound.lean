module

public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay

/-!
# Count and encode the decorated root table

The entrance stores one decoder for each declared site and one
flag for each original dart. The nested list encoding charges the
total slots and the number of row separators separately.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.TwoSorted
open scoped BigOperators

/-- Root flags use original dart numbers. Fringe slots use the
allocated occurrence directory. -/
def DecoratedRootNamesFit (darts fringes : ℕ) (rows : List (List DecoratedRootSlot)) : Prop :=
  ∀ slot ∈ rows.flatten, slot.2 < (if slot.1 then fringes else darts)

/-- Enlarging the allocated directory keeps every old root name. -/
theorem DecoratedRootNamesFit.extend {darts old next : ℕ} {rows : List (List DecoratedRootSlot)}
    (read : DecoratedRootNamesFit darts old rows) (grows : old ≤ next) :
    DecoratedRootNamesFit darts next rows := by
  intro slot present
  have atOld := read slot present
  split <;> split at atOld <;> first | contradiction | exact atOld | exact atOld.trans_le grows

private abbrev RowBits := listBitEncoding physicalRootPortBits

end SymPlGH.Record
