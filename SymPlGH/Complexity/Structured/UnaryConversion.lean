module

public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Converting an input-paid unary count to binary

The unary representation is a framed list of unit markers. Counting those
physical markers yields the same natural in its canonical binary encoding.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A standard two-tape program converts a unary natural word to binary. -/
noncomputable def unaryToBinary :
    Program ℕ ℕ unaryNatBitEncoding natBitEncoding :=
  (lengthFramedList unitBitEncoding).comp unaryMarkers

/-- The program converts a unary natural number to binary. -/
@[simp] theorem unaryToBinary_run (width : ℕ) :
    unaryToBinary.run width = width := by
  change (List.replicate width ()).length = width
  simp

end SymPlGH.Complexity.Structured
