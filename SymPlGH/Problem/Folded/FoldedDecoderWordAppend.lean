module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option

/-!
# Add the selected folded decoder to the addressed word tape

A nonempty decoder writes one forward letter. The constant uses
the original empty handle. Both branches keep the whole old prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity.Structured

abbrev FoldedDecoderWordAppend.N := natBitEncoding
open FoldedDecoderWordAppend
abbrev FoldedDecoderWordAppend.B := boolBitEncoding
abbrev FoldedDecoderWordAppend.W := addressedWordBits
abbrev FoldedDecoderWordAppend.State := prodBitEncoding W N
abbrev FoldedDecoderWordAppend.Name := optionBitEncoding N

def foldedDecoderLetterRow : Program ℕ AddressedWordRow N addressedWordRowBits :=
  ((optionSome (prodBitEncoding N B)).comp ((Program.identity N).fanout (constant N B false))).fanout
    (constant N WordCursor.cursorRowBits (false,false,0,0))

def appendFoldedLetter : Program (ℕ × (AddressedWord × ℕ)) (AddressedWord × ℕ)
    (prodBitEncoding N State) State := by
  let name := projectFirst N State
  let table := (projectFirst W N).comp (projectSecond N State)
  let row := foldedDecoderLetterRow.comp name
  let next := (lengthFramedList addressedWordRowBits).comp table
  let appended := (appendFramedList addressedWordRowBits).comp
    (table.fanout ((singletonFramedList addressedWordRowBits).comp row))
  exact appended.fanout next

/-- Use the assigned packet letter or keep the existing empty
address. The resulting number is the actual decoder word handle. -/
def appendFoldedDecoderWordProgram : Program (Option ℕ × (AddressedWord × ℕ)) (AddressedWord × ℕ)
    (prodBitEncoding Name State) State := by
  let choice := projectFirst Name State
  let previous := projectSecond Name State
  let name := (optionGetD N 0).comp choice
  let added := appendFoldedLetter.comp (name.fanout previous)
  exact (selectByBool State).comp (((optionIsSome N).comp choice).fanout (added.fanout previous))

end SymPlGH.NativeOwner
