module

public import SymPlGH.Core.Native.NativeWordAddressedOffsetProgram
public import SymPlGH.Core.Native.NativeWordCutCompilerBound

/-!
# Write an interval by two numbered cuts of the original word

The second machine reads the actual updated constructor tape and
the first machine's suffix address. Both retain the original
named letter entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity.Structured

abbrev NativeWordAddressedIntervalProgram.N := natBitEncoding
open NativeWordAddressedIntervalProgram
abbrev NativeWordAddressedIntervalProgram.R := addressedWordBits
abbrev NativeWordAddressedIntervalProgram.Pair := prodBitEncoding N N
abbrev RootsOffsets := prodBitEncoding Pair Pair

/-- The bit encoding of interval requests: an addressed word and two cuts. -/
abbrev addressedWordIntervalBits : BitEncoding (AddressedWord × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  prodBitEncoding R RootsOffsets

/-- The bit encoding of interval results. -/
abbrev addressedWordIntervalResultBits : BitEncoding (AddressedWord × (ℕ × ℕ × ℕ)) :=
  prodBitEncoding R (prodBitEncoding N Pair)

/-- The input carries the root, the empty-address and two
positions in the original word. -/
def addressedWordIntervalProgram :
    Program (AddressedWord × ((ℕ × ℕ) × (ℕ × ℕ))) (AddressedWord × (ℕ × ℕ × ℕ))
      addressedWordIntervalBits addressedWordIntervalResultBits := by
  let rows := projectFirst R RootsOffsets
  let input := projectSecond R RootsOffsets
  let roots := (projectFirst Pair Pair).comp input
  let cuts := (projectSecond Pair Pair).comp input
  let root := (projectFirst N N).comp roots
  let empty := (projectSecond N N).comp roots
  let start := (projectFirst N N).comp cuts
  let finish := (projectSecond N N).comp cuts
  let middleLength := subtract.comp (finish.fanout start)
  let first := addressedWordOffsetProgram.comp (rows.fanout (root.fanout (empty.fanout start)))
  let firstWords := (projectSecond R Pair).comp first
  let before := (projectFirst N N).comp firstWords
  let suffix := (projectSecond N N).comp firstWords
  let nextTable := (projectFirst R Pair).comp first
  let second := addressedWordOffsetProgram.comp (nextTable.fanout (suffix.fanout (empty.fanout middleLength)))
  exact ((projectFirst R Pair).comp second).fanout (before.fanout ((projectSecond R Pair).comp second))

end SymPlGH.NativeOwner
