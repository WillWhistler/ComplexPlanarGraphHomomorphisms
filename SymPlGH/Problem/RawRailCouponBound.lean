module

public import SymPlGH.Problem.RawDirectRailSeam
public import SymPlGH.Statement.EncodingSize

/-!
# Bit bound for a numerical marked sewing state
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH

private abbrev N := natBitEncoding
private abbrev U := unaryNatBitEncoding
private abbrev Edges := listBitEncoding (prodBitEncoding N N)
private abbrev Marks := listBitEncoding (listBitEncoding N)

end SymPlGH.TwoSorted.NativeRailPiece
