module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsCorrect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Option

/-!
# Costed homogeneous Boolean elimination

The parity solver eliminates equations with a right-hand side.
Here every right-hand side is zero. The same physical row loop computes a
triangular basis, and the framed filter counts its pivot columns.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity.Structured

private abbrev B := boolBitEncoding
private abbrev LB := listBitEncoding B
private abbrev R := prodBitEncoding LB B
private abbrev LR := listBitEncoding R
private abbrev O := optionBitEncoding R
private abbrev BS := listBitEncoding O
private abbrev OB := optionBitEncoding BS

end SymPlGH.Algorithm.Pfaffian
