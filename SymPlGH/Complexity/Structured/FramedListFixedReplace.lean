module

public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical replacement of one framed-list entry

The input word is a framed list paired with a replacement entry. A fixed
index is chosen when the program is built. The machine copies the prefix,
inserts the replacement, and copies the suffix after the old entry.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Replace the entry at a fixed position in a framed list. If the input
list is short, the same physical program appends the replacement. -/
noncomputable def replaceFixedFramedList
    {α : Type} (encoding : BitEncoding α) (index : ℕ) :
    Program (List α × α) (List α)
      (prodBitEncoding (listBitEncoding encoding) encoding)
      (listBitEncoding encoding) := by
  let L := listBitEncoding encoding
  let I := prodBitEncoding L encoding
  let old : Program (List α × α) (List α) I L :=
    projectFirst L encoding
  let new : Program (List α × α) α I encoding :=
    projectSecond L encoding
  let prefixPart : Program (List α × α) (List α) I L :=
    (takeFramedList encoding).comp
      ((constant I natBitEncoding index).fanout old)
  let suffixPart : Program (List α × α) (List α) I L :=
    (dropVariableFramedList encoding).comp
      ((constant I natBitEncoding (index + 1)).fanout old)
  let inserted : Program (List α × α) (List α) I L :=
    (singletonFramedList encoding).comp new
  exact (appendFramedList encoding).comp
    (prefixPart.fanout
      ((appendFramedList encoding).comp
        (inserted.fanout suffixPart)))

/-- The program replaces the entry at the fixed index by the replacement. -/
@[simp] theorem replaceFixedFramedList_run
    {α : Type} (encoding : BitEncoding α) (index : ℕ)
    (values : List α) (replacement : α) :
    (replaceFixedFramedList encoding index).run
      (values, replacement) =
      values.take index ++ replacement :: values.drop (index + 1) := by
  simp [replaceFixedFramedList]

end SymPlGH.Complexity.Structured
