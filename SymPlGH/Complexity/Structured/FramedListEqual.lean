module

public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Equality of two framed lists

A singleton first-occurrence scan compares arbitrary canonical list
encodings in source-paid standard TM2 time. This is useful for the
common-prefix tests in Mal'tsev witness membership.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Compare two framed lists by looking for the first in a singleton
containing the second. -/
noncomputable def equalFramedLists
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) :
    Program (List α × List α) Bool
      (prodBitEncoding (listBitEncoding encoding)
        (listBitEncoding encoding)) boolBitEncoding := by
  let L := listBitEncoding encoding
  let I := prodBitEncoding L L
  let first : Program (List α × List α) (List α) I L :=
    projectFirst L L
  let second : Program (List α × List α) (List α) I L :=
    projectSecond L L
  let singleton : Program (List α × List α) (List (List α)) I
      (listBitEncoding L) :=
    (singletonFramedList L).comp second
  let index : Program (List α × List α) ℕ I natBitEncoding :=
    (firstIndexFramedList L).comp (first.fanout singleton)
  let zero : Program (List α × List α) ℕ I natBitEncoding :=
    constant I natBitEncoding 0
  exact equal.comp (index.fanout zero)

/-- The program decides equality of two lists. -/
@[simp] theorem equalFramedLists_run
    {α : Type} [BEq α] [LawfulBEq α]
    (encoding : BitEncoding α) (first second : List α) :
    (equalFramedLists encoding).run (first, second) =
      (first == second) := by
  by_cases h : first = second
  · subst second
    simp [equalFramedLists, List.idxOf]
  · have hrev : second ≠ first := Ne.symm h
    simp [equalFramedLists, List.idxOf, h, hrev]

end SymPlGH.Complexity.Structured
