module

public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Source.CurrentWirePortVisits

/-!
# Scan the marked current wire up to its first physical passage

The row follows the current carrier from its vacuum. A true bit
marks an outer passage, and a false bit marks an internal transport.
The original coupon and port addresses remain in the traversal order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Original coupon and entry port on the current wire. -/
abbrev SweptWireAddress := ℕ × ℕ

/-- Boundary tag and original addressed occurrence. -/
abbrev SweptWireContact := Bool × SweptWireAddress

private abbrev B := boolBitEncoding
private abbrev N := natBitEncoding
private abbrev Address := prodBitEncoding N N
private abbrev Contact := prodBitEncoding B Address
private abbrev Row := listBitEncoding Contact

end SymPlGH.Source
