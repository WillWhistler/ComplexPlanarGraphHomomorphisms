module

public import SymPlGH.Core.Native.NativeFringeWordPersistence
public import SymPlGH.Core.Native.NativeWordAppendTrace
public import SymPlGH.Problem.NativeSource.NativeSourceOneArchiveCut
public import SymPlGH.Problem.Native.NativeFringePacketReplay

/-!
# Compile the two whole directed banks of a cleared white bigon

Each bank is the ordered concatenation of its original signed
portion handles. The same successor tape names both complete
banks and preserves all earlier addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_whiteBigonClearedBankWords := natBitEncoding
abbrev W_whiteBigonClearedBankWords := addressedWordBits
abbrev State_whiteBigonClearedBankWords := prodBitEncoding W_whiteBigonClearedBankWords N_whiteBigonClearedBankWords
abbrev WhiteBigonClearedBankWords.Addresses := listBitEncoding N_whiteBigonClearedBankWords
open WhiteBigonClearedBankWords
abbrev WhiteBigonClearedBankWords.Banks := prodBitEncoding Addresses Addresses

/-- Concatenate both banks on the same word tape with an
existing empty handle as the common initial word. -/
def addressedWhiteBigonClearedBankWordsProgram :
    Program ((AddressedWord × ℕ) × (List ℕ × List ℕ)) (AddressedWord × (ℕ × ℕ))
      (prodBitEncoding State_whiteBigonClearedBankWords Banks) (prodBitEncoding W_whiteBigonClearedBankWords (prodBitEncoding N_whiteBigonClearedBankWords N_whiteBigonClearedBankWords)) := by
  let initial := projectFirst State_whiteBigonClearedBankWords Banks
  let requested := projectSecond State_whiteBigonClearedBankWords Banks
  let ins := (projectFirst Addresses Addresses).comp requested
  let outs := (projectSecond Addresses Addresses).comp requested
  let first := groupedWordProgram.comp (initial.fanout ins)
  let table := (projectFirst W_whiteBigonClearedBankWords N_whiteBigonClearedBankWords).comp first
  let empty := (projectSecond W_whiteBigonClearedBankWords N_whiteBigonClearedBankWords).comp initial
  let second := groupedWordProgram.comp ((table.fanout empty).fanout outs)
  exact ((projectFirst W_whiteBigonClearedBankWords N_whiteBigonClearedBankWords).comp second).fanout
    (((projectSecond W_whiteBigonClearedBankWords N_whiteBigonClearedBankWords).comp first).fanout ((projectSecond W_whiteBigonClearedBankWords N_whiteBigonClearedBankWords).comp second))

section Native

open SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one) {n : ℕ} (words : WordDag ℕ n)

local notation "Port" => fun i => NativeSourceOneSegment.cutPorts (letter i)

end Native

end SymPlGH.Record
