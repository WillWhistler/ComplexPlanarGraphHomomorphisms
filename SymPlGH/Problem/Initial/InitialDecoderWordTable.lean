module

public import SymPlGH.Problem.Initial.InitialDegreeTwoDecoderLabel
public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Problem.NormAddressedWords
public import SymPlGH.Complexity.Structured.Natural

/-!
# The original field decoder words and their addresses

An entrance field packet is one letter. Its semantic name is the
original combined site number. The site retains this word handle
when its decoder is moved to a host interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.TwoSorted

abbrev N_initialDecoderWordTable := natBitEncoding
abbrev InitialDecoderWordTable.Tag := prodBitEncoding boolBitEncoding N_initialDecoderWordTable
open InitialDecoderWordTable
abbrev InitialDecoderWordTable.Tags := listBitEncoding Tag

def decoderLetterProgram : Program (ℕ × (Bool × ℕ)) AddressedWordRow (prodBitEncoding N_initialDecoderWordTable Tag)
    addressedWordRowBits :=
  let input := prodBitEncoding N_initialDecoderWordTable Tag
  let name := (projectFirst N_initialDecoderWordTable Tag).fanout (constant input boolBitEncoding false)
  ((optionSome (prodBitEncoding N_initialDecoderWordTable boolBitEncoding)).comp name).fanout
    (constant input WordCursor.cursorRowBits (false,false,0,0))

def originalDecoderRowsProgram : Program (List (Bool × ℕ)) AddressedWord Tags addressedWordBits :=
  let empty := constant Tags addressedWordBits [(WordNode.empty : WordNode ℕ ℕ).addressedRow]
  let letters := (mapFramedList decoderLetterProgram).comp (enumerateFramedList Tag)
  (appendFramedList addressedWordRowBits).comp (empty.fanout letters)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_initialDecoderWordTable := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_initialDecoderWordTable := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev g (x : Input_initialDecoderWordTable D) := x.val.val.val.val.graph

/-- Emit the original word addresses and their field labels in
one pass over the original combined site roster. -/
def framedInitialDecoderWordTableProgram :
    Program (Input_initialDecoderWordTable D) (AddressedWord × List (Bool × ℕ)) (I_initialDecoderWordTable D)
      (prodBitEncoding addressedWordBits Tags) :=
  (originalDecoderRowsProgram.fanout (Program.identity Tags)).comp (framedInitialDecoderTaggedRowsProgram D)

/-- Use the existing original decoder handle when the numbered
first contraction moves it to a host fringe. -/
def framedInitialDegreeTwoDecoderWordProgram :
    Program (Input_initialDecoderWordTable D) ℕ (I_initialDecoderWordTable D) N_initialDecoderWordTable :=
  successor.comp ((projectFirst N_initialDecoderWordTable (optionBitEncoding Tag)).comp (framedInitialDegreeTwoDecoderLabelProgram D))

def initialDecoderPacketNumberProgram : Program (Bool × ℕ) ℕ Tag N_initialDecoderWordTable :=
  let j := projectSecond boolBitEncoding N_initialDecoderWordTable
  let above := add.comp ((constant Tag N_initialDecoderWordTable D.presentation.leftFields.length).fanout j)
  (selectByBool N_initialDecoderWordTable).comp ((projectFirst boolBitEncoding N_initialDecoderWordTable).fanout (above.fanout j))

/-- Keep the original handles and bind their leaves to the fixed
packet alphabet from the public input's two field menus. -/
def framedInitialDecoderPacketWordProgram : Program (Input_initialDecoderWordTable D) AddressedWord (I_initialDecoderWordTable D) addressedWordBits :=
  let words := framedInitialDecoderWordTableProgram D
  let names := (mapFramedList (initialDecoderPacketNumberProgram D)).comp (projectSecond addressedWordBits Tags)
  bindAddressedWordProgram.comp ((names.fanout (projectFirst addressedWordBits Tags)).comp words)

end SymPlGH.Record
