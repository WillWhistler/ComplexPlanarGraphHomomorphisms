module

public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Costed framed-list insertion and replacement

Both machines use source-paid prefix/suffix scans and framed append.
The natural-number position controls comparisons only. For an in-range
position, the output is the usual `insertIdx` or `set` list.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev BooleanCSPPairChordFramedEditProgram.N := natBitEncoding
open BooleanCSPPairChordFramedEditProgram

/-- The polynomial-time program sending `(index, (value, values))` to `values.take index ++ [value]
    ++ values.drop index`. -/
noncomputable def framedInsertAtProgram
    {α : Type} (encoding : BitEncoding α) :
    Program (ℕ × (α × List α)) (List α)
      (prodBitEncoding N
        (prodBitEncoding encoding (listBitEncoding encoding)))
      (listBitEncoding encoding) := by
  let E := encoding
  let L := listBitEncoding E
  let I := prodBitEncoding N (prodBitEncoding E L)
  let index : Program _ ℕ I N := projectFirst N (prodBitEncoding E L)
  let rest : Program _ (α × List α) I (prodBitEncoding E L) :=
    projectSecond N (prodBitEncoding E L)
  let value : Program _ α I E := (projectFirst E L).comp rest
  let values : Program _ (List α) I L := (projectSecond E L).comp rest
  let split := (splitAtFramedList E).comp (index.fanout values)
  let before := (projectFirst L L).comp split
  let after := (projectSecond L L).comp split
  let single := (singletonFramedList E).comp value
  exact (appendFramedList E).comp
    (((appendFramedList E).comp (before.fanout single)).fanout after)

/-- The framed insertion program inserts a value at an index. -/
@[simp] theorem framedInsertAtProgram_run
    {α : Type} (encoding : BitEncoding α)
    (index : ℕ) (value : α) (values : List α) :
    (framedInsertAtProgram encoding).run (index, (value, values)) =
      values.take index ++ [value] ++ values.drop index := by
  simp [framedInsertAtProgram]

private theorem insertIdx_eq_take_append_drop
    {α : Type} (values : List α) (index : ℕ) (value : α)
    (hindex : index ≤ values.length) :
    values.insertIdx index value =
      values.take index ++ [value] ++ values.drop index := by
  induction values generalizing index with
  | nil =>
      have hzero : index = 0 := Nat.eq_zero_of_le_zero (by simpa using hindex)
      subst index
      simp
  | cons head tail ih =>
      cases index with
      | zero => simp
      | succ index =>
          have h : index ≤ tail.length := by simpa using hindex
          simp [List.insertIdx_succ_cons, ih index h]

/-- The framed insertion program writes the list with the value inserted. -/
theorem framedInsertAtProgram_exact
    {α : Type} (encoding : BitEncoding α)
    (index : ℕ) (value : α) (values : List α)
    (hindex : index ≤ values.length) :
    (framedInsertAtProgram encoding).run (index, (value, values)) =
      values.insertIdx index value := by
  rw [framedInsertAtProgram_run]
  exact (insertIdx_eq_take_append_drop values index value hindex).symm

/-- The polynomial-time program sending `(index, (value, values))` to `values.take index ++ [value]
    ++ values.drop (index + 1)`. -/
noncomputable def framedReplaceAtProgram
    {α : Type} (encoding : BitEncoding α) :
    Program (ℕ × (α × List α)) (List α)
      (prodBitEncoding N
        (prodBitEncoding encoding (listBitEncoding encoding)))
      (listBitEncoding encoding) := by
  let E := encoding
  let L := listBitEncoding E
  let I := prodBitEncoding N (prodBitEncoding E L)
  let index : Program _ ℕ I N := projectFirst N (prodBitEncoding E L)
  let rest : Program _ (α × List α) I (prodBitEncoding E L) :=
    projectSecond N (prodBitEncoding E L)
  let value : Program _ α I E := (projectFirst E L).comp rest
  let values : Program _ (List α) I L := (projectSecond E L).comp rest
  let before := (takeFramedList E).comp (index.fanout values)
  let after := (dropVariableFramedList E).comp
    ((successor.comp index).fanout values)
  let single := (singletonFramedList E).comp value
  exact (appendFramedList E).comp
    (((appendFramedList E).comp (before.fanout single)).fanout after)

/-- The framed replace program rebuilds the list with the value at position `index`. -/
@[simp] theorem framedReplaceAtProgram_run
    {α : Type} (encoding : BitEncoding α)
    (index : ℕ) (value : α) (values : List α) :
    (framedReplaceAtProgram encoding).run (index, (value, values)) =
      values.take index ++ [value] ++ values.drop (index + 1) := by
  simp [framedReplaceAtProgram]

end SymPlGH.Bridge
