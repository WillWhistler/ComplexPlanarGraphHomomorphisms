module

public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Dropping a fixed number of framed entries

The prefix length is chosen when constructing the program. Each step
selects and erases the first physical frame. This is used to skip the eight
fixed fields of a raw shape record before traversing its port rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Remove the first framed entry, or leave an empty list empty. -/
noncomputable def dropFirstFramedList {α : Type} (encoding : BitEncoding α) :
    Program (List α) (List α)
      (listBitEncoding encoding) (listBitEncoding encoding) :=
  (projectSecond (optionBitEncoding encoding)
    (listBitEncoding encoding)).comp
    ((selectEraseFramedList encoding).comp
      ((constant (listBitEncoding encoding) natBitEncoding 0).fanout
        (Program.identity (listBitEncoding encoding))))

/-- The program removes the first entry of a list. -/
@[simp] theorem dropFirstFramedList_run {α : Type}
    (encoding : BitEncoding α) (values : List α) :
    (dropFirstFramedList encoding).run values = values.drop 1 := by
  simp [dropFirstFramedList]

/-- Drop a construction-time constant number of physical list frames. -/
noncomputable def dropPrefixFramedList {α : Type} (encoding : BitEncoding α) :
    (n : ℕ) → Program (List α) (List α)
      (listBitEncoding encoding) (listBitEncoding encoding)
  | 0 => Program.identity (listBitEncoding encoding)
  | n + 1 => (dropPrefixFramedList encoding n).comp
      (dropFirstFramedList encoding)

/-- The program for a fixed `n` removes the first `n` entries of a list. -/
@[simp] theorem dropPrefixFramedList_run {α : Type}
    (encoding : BitEncoding α) (n : ℕ) (values : List α) :
    (dropPrefixFramedList encoding n).run values = values.drop n := by
  induction n generalizing values with
  | zero => simp [dropPrefixFramedList]
  | succ n ih => simp [dropPrefixFramedList, ih]

end SymPlGH.Complexity.Structured
