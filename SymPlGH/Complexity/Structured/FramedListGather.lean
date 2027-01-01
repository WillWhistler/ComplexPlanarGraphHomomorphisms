module

public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid indexed gathering from a framed list

One retained source table and a framed index row determine every
selected entry. A nested index row provides one selected row per
source vertex. Both operations are standard TM2 compositions and
charge their complete framed inputs and outputs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Read each listed index from one retained framed table. Invalid
indices return the explicit default. -/
noncomputable def gatherFramedList
    {α : Type} (encoding : BitEncoding α) (default : α) :
    Program (List α × List ℕ) (List α)
      (prodBitEncoding (listBitEncoding encoding)
        (listBitEncoding natBitEncoding))
      (listBitEncoding encoding) :=
  retainedWordRow
    ((selectFramedListGetD encoding default).comp
      (swapProduct (listBitEncoding encoding) natBitEncoding))

/-- The program reads the table at each index of the index list, using the default for indices out
    of range. -/
@[simp] theorem gatherFramedList_run
    {α : Type} (encoding : BitEncoding α) (default : α)
    (table : List α) (indices : List ℕ) :
    (gatherFramedList encoding default).run
      (table, indices) =
      indices.map fun index => table[index]?.getD default :=
  rfl

/-- Apply the gather to every framed index row while retaining the
same table. -/
noncomputable def gatherNestedFramedList
    {α : Type} (encoding : BitEncoding α) (default : α) :
    Program (List α × List (List ℕ)) (List (List α))
      (prodBitEncoding (listBitEncoding encoding)
        (listBitEncoding (listBitEncoding natBitEncoding)))
      (listBitEncoding (listBitEncoding encoding)) :=
  retainedWordRow (gatherFramedList encoding default)

/-- The program reads the table at every index of every index row, using the default out of range. -/
@[simp] theorem gatherNestedFramedList_run
    {α : Type} (encoding : BitEncoding α) (default : α)
    (table : List α) (indexRows : List (List ℕ)) :
    (gatherNestedFramedList encoding default).run
      (table, indexRows) =
      indexRows.map fun row =>
        row.map fun index => table[index]?.getD default :=
  rfl

end SymPlGH.Complexity.Structured
