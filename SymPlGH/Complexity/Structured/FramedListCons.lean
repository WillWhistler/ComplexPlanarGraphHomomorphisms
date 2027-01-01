module

public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical cons on a framed list

The new first entry is framed as a singleton and appended to the already
framed tail. Both input parts are copied with their exact encodings.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Prepend one encoded entry to a framed list in polynomial time. -/
noncomputable def consFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program (α × List α) (List α)
      (prodBitEncoding encoding (listBitEncoding encoding))
      (listBitEncoding encoding) :=
  (appendFramedList encoding).comp
    ((singletonFramedList encoding).parallel
      (Program.identity (listBitEncoding encoding)))

/-- The program prepends the head to the tail. -/
@[simp] theorem consFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (head : α) (tail : List α) :
    (consFramedList encoding).run (head, tail) =
      head :: tail := by
  simp [consFramedList]

end SymPlGH.Complexity.Structured
