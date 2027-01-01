module

public import SymPlGH.Core.Native.NativeWordAppendTrace
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# The signed letters of the fixed entrance packet menu

Store both orientations of each fixed source-one incidence once,
after the existing letter numbers. An old ribbon occurrence can cite these addresses without adding
any new letter for its own two directions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner.WordDag

end SymPlGH.NativeOwner.WordDag

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev Row := prodBitEncoding N boolBitEncoding
private abbrev Rows := listBitEncoding Row
private abbrev Input := prodBitEncoding addressedWordBits Rows
private abbrev Output := prodBitEncoding addressedWordBits (listBitEncoding N)

end SymPlGH.Record
