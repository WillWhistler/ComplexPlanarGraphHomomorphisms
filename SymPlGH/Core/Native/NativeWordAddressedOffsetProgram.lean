module

public import SymPlGH.Core.Native.NativeWordAddressedCountProgram
public import SymPlGH.Core.Native.NativeWordAddressedInterval

/-!
# Cut the original addressed word at a binary offset

Read and count the original roster, locate the cut in that same
roster, and write the two pieces using its existing named rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity.Structured

abbrev NativeWordAddressedOffsetProgram.N := natBitEncoding
open NativeWordAddressedOffsetProgram
abbrev NativeWordAddressedOffsetProgram.B := boolBitEncoding
abbrev NativeWordAddressedOffsetProgram.R := addressedWordBits
abbrev NativeWordAddressedOffsetProgram.H := WordCursor.cursorRowBits
abbrev NativeWordAddressedOffsetProgram.Name := optionBitEncoding (prodBitEncoding N B)
abbrev NativeWordAddressedOffsetProgram.L := listBitEncoding B
abbrev NativeWordAddressedOffsetProgram.Pair := prodBitEncoding N N
abbrev NativeWordAddressedOffsetProgram.Triple := prodBitEncoding N Pair

/-- The bit encoding of offset requests: an addressed word and a triple. -/
abbrev addressedWordOffsetBits : BitEncoding (AddressedWord × (ℕ × ℕ × ℕ)) :=
  prodBitEncoding R Triple

/-- The original root, empty-address and desired prefix length
determine the two new handles. The machine derives the path. -/
def addressedWordOffsetProgram :
    Program (AddressedWord × (ℕ × ℕ × ℕ)) (AddressedWord × (ℕ × ℕ))
      addressedWordOffsetBits (prodBitEncoding R Pair) := by
  let rows := projectFirst R Triple
  let input := projectSecond R Triple
  let root := (projectFirst N Pair).comp input
  let rest := (projectSecond N Pair).comp input
  let empty := (projectFirst N N).comp rest
  let offset := (projectSecond N N).comp rest
  let operators := (mapFramedList (projectSecond Name H)).comp rows
  let counts := addressedWordCountProgram.comp rows
  let search := WordCursor.locateCutProgram.comp ((operators.fanout counts).fanout (root.fanout offset))
  let side := (projectFirst B L).comp search
  let descend := (projectSecond B L).comp search
  exact addressedWordCutProgram.comp (rows.fanout ((root.fanout (empty.fanout side)).fanout descend))

end SymPlGH.NativeOwner
