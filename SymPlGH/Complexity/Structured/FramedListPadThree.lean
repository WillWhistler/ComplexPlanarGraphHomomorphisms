module

public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Polynomial-time padding of an opaque framed row to three entries

The machine copies complete element frames and never interprets their payloads.
It retains the first three entries of a long row, duplicates the sole entry
of a singleton row twice, and duplicates the second entry of a two-entry row.
Empty rows remain empty; the formula-level contradiction branch handles those.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Total three-entry padding, independent of the element type. -/
def padThreeValues {α : Type} : List α → List α
  | [] => []
  | [a] => [a, a, a]
  | [a, b] => [a, b, b]
  | a :: b :: c :: _ => [a, b, c]

/-- A generic standard-bit program for the three-entry row operation.
All branching uses the physically computed framed-list length. -/
noncomputable def padThreeFramedList {α : Type}
    (encoding : BitEncoding α) :
    Program (List α) (List α)
      (listBitEncoding encoding) (listBitEncoding encoding) := by
  let L := listBitEncoding encoding
  let ident : Program (List α) (List α) L L :=
    Program.identity L
  let empty : Program (List α) (List α) L L :=
    constant L L []
  let append := appendFramedList encoding
  let takeThree : Program (List α) (List α) L L :=
    (takeFramedList encoding).comp
      ((constant L natBitEncoding 3).fanout ident)
  let duplicate : Program (List α) (List α) L L :=
    append.comp (ident.fanout ident)
  let isOne : Program (List α) Bool L boolBitEncoding :=
    equal.comp
      ((lengthFramedList encoding).fanout
        (constant L natBitEncoding 1))
  let isTwo : Program (List α) Bool L boolBitEncoding :=
    equal.comp
      ((lengthFramedList encoding).fanout
        (constant L natBitEncoding 2))
  let extraOne : Program (List α) (List α) L L :=
    (selectByBool L).comp
      (isOne.fanout (duplicate.fanout empty))
  let extraTwo : Program (List α) (List α) L L :=
    (selectByBool L).comp
      (isTwo.fanout
        ((dropPrefixFramedList encoding 1).fanout empty))
  let extras : Program (List α) (List α) L L :=
    append.comp (extraOne.fanout extraTwo)
  let assembled : Program (List α) (List α) L L :=
    append.comp (takeThree.fanout extras)
  exact assembled.transport padThreeValues (by
    intro values
    dsimp [assembled, extras, extraOne, extraTwo,
      isOne, isTwo, takeThree, duplicate, ident, empty,
      append]
    rcases values with _ | ⟨a, rest⟩
    · rfl
    rcases rest with _ | ⟨b, rest⟩
    · rfl
    rcases rest with _ | ⟨c, rest⟩
    · rfl
    rfl)

/-- The program pads or truncates a row to three entries by `padThreeValues`. -/
@[simp] theorem padThreeFramedList_run {α : Type}
    (encoding : BitEncoding α) (values : List α) :
    (padThreeFramedList encoding).run values =
      padThreeValues values := rfl

/-- Map the checked row padder over a table of opaque framed rows. -/
noncomputable def mapPadThreeFramedLists {α : Type}
    (encoding : BitEncoding α) :
    Program (List (List α)) (List (List α))
      (listBitEncoding (listBitEncoding encoding))
      (listBitEncoding (listBitEncoding encoding)) :=
  (mapFramedList (padThreeFramedList encoding)).transport
    (fun rows => rows.map padThreeValues)
    (by intro rows; rfl)

/-- The program pads or truncates every row to three entries by `padThreeValues`. -/
@[simp] theorem mapPadThreeFramedLists_run {α : Type}
    (encoding : BitEncoding α) (rows : List (List α)) :
    (mapPadThreeFramedLists encoding).run rows =
      rows.map padThreeValues := rfl

end SymPlGH.Complexity.Structured
