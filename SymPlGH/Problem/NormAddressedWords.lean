module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Problem.NormWordBindings
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Bind both norm words on the original instruction tables

Each copy changes the names at letter rows. The operators, their
orientation and the original operand addresses stay in place.
The two replicas use the same exact public seam names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_normAddressedWords := natBitEncoding
abbrev B_normAddressedWords := boolBitEncoding
abbrev NormAddressedWords.Row := listBitEncoding N_normAddressedWords
open NormAddressedWords
abbrev NormAddressedWords.Leaf := prodBitEncoding N_normAddressedWords B_normAddressedWords
abbrev NormAddressedWords.Name := optionBitEncoding Leaf
abbrev NormAddressedWords.S := WordCursor.cursorRowBits

def bindAddressedWordRow : Program (List ℕ × AddressedWordRow) AddressedWordRow
    (prodBitEncoding Row addressedWordRowBits) addressedWordRowBits := by
  let source := prodBitEncoding Row addressedWordRowBits
  let entry := projectSecond Row addressedWordRowBits
  let letter := (projectFirst Name S).comp entry
  let operators := (projectSecond Name S).comp entry
  let hadName := (optionIsSome Leaf).comp letter
  let data := (optionGetD Leaf (0,false)).comp letter
  let slot := (projectFirst N_normAddressedWords B_normAddressedWords).comp data
  let orientation := (projectSecond N_normAddressedWords B_normAddressedWords).comp data
  let name := (selectFramedListGetD N_normAddressedWords 0).comp (slot.fanout (projectFirst Row addressedWordRowBits))
  let bound := (optionSome Leaf).comp (name.fanout orientation)
  let chosen := (selectByBool Name).comp (hadName.fanout (bound.fanout (constant source Name none)))
  exact chosen.fanout operators

/-- The program binding an addressed word to a scope. -/
def bindAddressedWordProgram : Program (List ℕ × AddressedWord) AddressedWord
    (prodBitEncoding Row addressedWordBits) addressedWordBits := retainedWordRow bindAddressedWordRow

/-- The scope of the norm words. -/
abbrev NormWordScope := List ℕ × (List ℕ × List ℕ)
/-- The bit encoding of `NormWordScope`. -/
abbrev normWordScopeBits : BitEncoding NormWordScope := prodBitEncoding Row (prodBitEncoding Row Row)
private abbrev WordPair := prodBitEncoding addressedWordBits addressedWordBits

end SymPlGH.TwoSorted
