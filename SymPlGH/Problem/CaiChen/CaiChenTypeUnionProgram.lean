module

public import SymPlGH.Problem.CaiChen.CaiChenTypeCacheProgram
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Source-paid union of Cai–Chen child types

`ComputeType` combines one type per supported next-coordinate value.
Flattening and deduplicating their physical label rows gives a
standard-TM2 program for the union. Its exact semantic theorem uses
the proved parent = child-union identity; construction of the child
rows and the recursive call schedule remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

/-- Flatten all child type rows and keep one copy of each class label.
Every loop is paid for by the framed input rows. -/
noncomputable def typeUnionProgram (d : ℕ) :
    Program (List (List (Fin d))) (List (Fin d))
      (listBitEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding (finBitEncoding d)) :=
  (dedupFramedList (finBitEncoding d)).comp
    (flattenFramedList (finBitEncoding d))

/-- A class lies in the union of child types exactly when it lies in some child type. -/
theorem mem_typeUnionProgram_run
    (d : ℕ) (children : List (List (Fin d)))
    (classId : Fin d) :
    classId ∈ (typeUnionProgram d).run children ↔
      ∃ row ∈ children, classId ∈ row := by
  simp only [typeUnionProgram, Program.comp_run,
    mem_dedupFramedList_run,
    flattenFramedList_run]
  exact List.mem_flatten

/-- The union of child types has no repetitions. -/
theorem typeUnionProgram_run_nodup
    (d : ℕ) (children : List (List (Fin d))) :
    ((typeUnionProgram d).run children).Nodup := by
  simp only [typeUnionProgram, Program.comp_run,
    flattenFramedList_run]
  exact dedupFramedList_run_nodup
    (finBitEncoding d) children.flatten

end SymPlGH.Problem.CaiChen
