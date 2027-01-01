module

public import SymPlGH.Core.Native.NativeWordCursorLocateProgram

/-!
# The counted search reads the exact original cut

Each useful clock entry moves down one edge of the actual word
DAG. At a boundary, subsequent clock entries leave the address
and the saved path literally unchanged.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordCursor

variable {A : Type*} {n : ℕ} (d : WordDag A n)

/-- The numerical constructor and count rows use the same original
addresses. The count row records lengths of denotations only. -/
def locateRows : LocateRows := (cursorTable d,List.ofFn d.letterCount)

@[simp] theorem NativeWordCursorLocateCorrect.countAt (i : Fin n) :
    (locateRows d).2[i.val]?.getD 0 = d.letterCount i := by
  simp only [locateRows,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
open NativeWordCursorLocateCorrect

private theorem still (state : LocateState) (stop : locateStep state = state) (clock : List Unit) :
    clock.foldl (fun s _ => locateStep s) state = state := by
  induction clock with
  | nil => rfl
  | cons _ clock previous => rw [List.foldl_cons,stop,previous]

end SymPlGH.NativeOwner.WordCursor
