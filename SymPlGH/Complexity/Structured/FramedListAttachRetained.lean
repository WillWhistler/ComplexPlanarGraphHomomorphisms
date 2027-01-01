module

public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Attach one retained value to every framed row entry

The retained-row TM2 reads the shared value once and emits the pairs
in the original entry order. This is useful when an interpolation
query row must be joined with one public occurrence count before
scalar correction.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- From a framed entry row and one retained value, physically print
the entry/value pairs. The complete row and retained value pay for
the output size. -/
noncomputable def attachRetainedToFramedList
    {Entry Retained : Type}
    (entryEncoding : BitEncoding Entry)
    (retainedEncoding : BitEncoding Retained) :
    Program (List Entry × Retained) (List (Entry × Retained))
      (prodBitEncoding (listBitEncoding entryEncoding)
        retainedEncoding)
      (listBitEncoding (prodBitEncoding entryEncoding
        retainedEncoding)) :=
  (retainedWordRow
    (swapProduct retainedEncoding entryEncoding)).comp
      (swapProduct (listBitEncoding entryEncoding)
        retainedEncoding)

/-- The program pairs every entry of the list with the retained value, in order. -/
@[simp] theorem attachRetainedToFramedList_run
    {Entry Retained : Type}
    (entryEncoding : BitEncoding Entry)
    (retainedEncoding : BitEncoding Retained)
    (entries : List Entry) (retained : Retained) :
    (attachRetainedToFramedList entryEncoding retainedEncoding).run
      (entries, retained) =
        entries.map fun entry => (entry, retained) := by
  simp [attachRetainedToFramedList]

end SymPlGH.Complexity.Structured
