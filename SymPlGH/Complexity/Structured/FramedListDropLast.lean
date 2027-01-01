module

public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Constant

/-!
# Drop the final framed entry

The physical frame supplies the length. Subtracting one and taking
that many entries is a standard-TM2 operation even on an empty row.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Remove the last element of an encoded framed list. -/
noncomputable def dropLastFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program (List α) (List α)
      (listBitEncoding encoding) (listBitEncoding encoding) := by
  let L := listBitEncoding encoding
  let zero : Program (List α) ℕ L natBitEncoding :=
    constant L natBitEncoding 0
  let count : Program (List α) ℕ L natBitEncoding :=
    subtractSucc.comp
      ((lengthFramedList encoding).fanout zero)
  exact (takeFramedList encoding).comp
    (count.fanout (Program.identity L))

/-- The program removes the last entry of a list. -/
@[simp] theorem dropLastFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (values : List α) :
    (dropLastFramedList encoding).run values =
      values.dropLast := by
  simp [dropLastFramedList, List.dropLast_eq_take]

end SymPlGH.Complexity.Structured
