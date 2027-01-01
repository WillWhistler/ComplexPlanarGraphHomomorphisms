module

public import SymPlGH.Source.Numeric.NumericChargeWordCappedSweepProgram

/-!
# Encoded size of bounded symbolic charge-word tables

One word is stored at each physical dart. If each word has at most
that many letters and every letter is a dart identifier, the entire
word table has a fixed polynomial bit-size bound. The retained rows,
root, and rotation table are already present in the initial state.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity

private abbrev N := natBitEncoding
private abbrev LN := listBitEncoding N
private abbrev LLN := listBitEncoding LN
private abbrev RowsEncoding :=
  listBitEncoding (prodBitEncoding LN N)
private abbrev FixedEncoding :=
  prodBitEncoding (prodBitEncoding RowsEncoding N) LN

end SymPlGH.Source
