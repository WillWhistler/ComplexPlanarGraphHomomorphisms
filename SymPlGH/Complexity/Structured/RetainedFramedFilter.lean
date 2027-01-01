module

public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Filter source-paid entries against a retained encoded context

The source program prints a physically framed entry list. The
retained context is paired with each entry, passed through a costed
Boolean client, and projected away after filtering. Every loop is
charged to the source row or the retained client.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A source-paid filter whose predicate can read the whole retained
context for each physical entry. -/
noncomputable def retainedFramedFilter
    {Retained Entry : Type}
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (source : Program Retained (List Entry)
      retainedEncoding (listBitEncoding entryEncoding))
    (predicate : Program (Retained × Entry) Bool
      (prodBitEncoding retainedEncoding entryEncoding)
      boolBitEncoding) :
    Program Retained (List Entry)
      retainedEncoding (listBitEncoding entryEncoding) := by
  let E := prodBitEncoding retainedEncoding entryEncoding
  let paired : Program Retained
      (List (Retained × Entry)) retainedEncoding
      (listBitEncoding E) :=
    (retainedWordRow (Program.identity E)).comp
      ((Program.identity retainedEncoding).fanout source)
  let filtered : Program Retained
      (List (Retained × Entry)) retainedEncoding
      (listBitEncoding E) :=
    (filterFramedList predicate).comp paired
  exact (mapFramedList
    (projectSecond retainedEncoding entryEncoding)).comp
      filtered

/-- The program keeps the source entries on which the predicate holds together with the retained
    context. -/
@[simp] theorem retainedFramedFilter_run
    {Retained Entry : Type}
    (retainedEncoding : BitEncoding Retained)
    (entryEncoding : BitEncoding Entry)
    (source : Program Retained (List Entry)
      retainedEncoding (listBitEncoding entryEncoding))
    (predicate : Program (Retained × Entry) Bool
      (prodBitEncoding retainedEncoding entryEncoding)
      boolBitEncoding)
    (retained : Retained) :
    (retainedFramedFilter retainedEncoding
      entryEncoding source predicate).run retained =
        (source.run retained).filter fun entry =>
          predicate.run (retained, entry) := by
  simp only [retainedFramedFilter,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run, retainedWordRow_run,
    Program.fanout_run, Program.identity_run]
  induction source.run retained with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, List.filter_cons]
      cases h : predicate.run (retained, entry) <;>
        simp [ih]

end SymPlGH.Complexity.Structured
