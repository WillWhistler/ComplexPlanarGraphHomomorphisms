module

public import SymPlGH.Problem.Native.NativeWireDirectoryMates
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Write both directed handles of one new native wire

The forward handle already names its exact paid packet. One
new instruction supplies the signed mate at the current end
of the addressed array.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_nativeWirePairProgram := natBitEncoding
abbrev W_nativeWirePairProgram := addressedWordBits
abbrev Input_nativeWirePairProgram := prodBitEncoding W_nativeWirePairProgram N_nativeWirePairProgram
abbrev NativeWirePairProgram.Labels := optionBitEncoding (prodBitEncoding N_nativeWirePairProgram boolBitEncoding)
open NativeWirePairProgram

/-- Retain the existing forward root and append its literal
signed mate as the reverse root. -/
def nativeWirePairProgram : Program (AddressedWord × ℕ) (AddressedWord × (ℕ × ℕ))
    Input_nativeWirePairProgram (prodBitEncoding W_nativeWirePairProgram (prodBitEncoding N_nativeWirePairProgram N_nativeWirePairProgram)) := by
  let previous := projectFirst W_nativeWirePairProgram N_nativeWirePairProgram
  let forward := projectSecond W_nativeWirePairProgram N_nativeWirePairProgram
  let backward := (lengthFramedList addressedWordRowBits).comp previous
  let row : Program (AddressedWord × ℕ) AddressedWordRow Input_nativeWirePairProgram addressedWordRowBits :=
    (constant Input_nativeWirePairProgram Labels none).fanout
      ((constant Input_nativeWirePairProgram boolBitEncoding true).fanout
        ((constant Input_nativeWirePairProgram boolBitEncoding true).fanout (forward.fanout (constant Input_nativeWirePairProgram N_nativeWirePairProgram 0))))
  let written := (appendFramedList addressedWordRowBits).comp
    (previous.fanout ((singletonFramedList addressedWordRowBits).comp row))
  exact written.fanout (forward.fanout backward)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

end SymPlGH.Record
