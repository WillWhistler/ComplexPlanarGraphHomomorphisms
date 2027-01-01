module

public import SymPlGH.Bridge.FieldPivotRowFoldCorrect

/-!
# Physical pivot fold over a supplied coordinate order

The compact feature basis uses functions on a finite coordinate
type, while the standard fixed-field machine uses framed lists and
numeric pivots. A row is serialized in the caller's coordinate
order. Its numeric pivot is the first occurrence of its designated
pivot value. This works even if the coordinate list has duplicates,
and the serialization of an earlier row does not change when later
rows are appended.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  {I : Type} [DecidableEq I]

/-- Stable numeric serialization of rows with named pivots, in the
supplied coordinate order. A pivot absent from the order yields an
out-of-range index; the correctness theorem requires membership. -/
def coordinateNumericPivotRows
    (coordinateOrder : List I)
    (rows : List (PivotRow I P.K)) :
    List (ℕ × List P.K) :=
  rows.map fun row =>
    (coordinateOrder.idxOf row.1,
      coordinateOrder.map row.2)

end SymPlGH.Bridge
