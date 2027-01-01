module

public import SymPlGH.Problem.Entrance.EntranceHalfLaneNumbering

/-!
# Serialize the two original directed words of shared sockets

Each comparison reads the two socket words through the same ranked
old shore columns. The directed words keep their transverse order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

abbrev N_entranceHalfLaneSocketRows := natBitEncoding
abbrev B_entranceHalfLaneSocketRows := boolBitEncoding
private abbrev Key := entranceHalfLaneKeyBits
abbrev Table_entranceHalfLaneSocketRows := entranceHalfLaneKeysBits
abbrev EntranceHalfLaneSocketRows.Port := templateSocketBits
open EntranceHalfLaneSocketRows
abbrev Word_entranceHalfLaneSocketRows := listBitEncoding B_entranceHalfLaneSocketRows
abbrev Bits_entranceHalfLaneSocketRows := entranceHalfLaneShorePairBits
abbrev EntranceHalfLaneSocketRows.Col := listBitEncoding Port

/-- The bit encoding of `List TemplateSocket × List TemplateSocket`, as pairs of `Col` and `Col`. -/
abbrev entranceHalfLaneSocketPairBits : BitEncoding (List TemplateSocket × List TemplateSocket) :=
  prodBitEncoding Col Col

abbrev Pair_entranceHalfLaneSocketRows := entranceHalfLaneSocketPairBits
abbrev Entry_entranceHalfLaneSocketRows := prodBitEncoding N_entranceHalfLaneSocketRows B_entranceHalfLaneSocketRows
abbrev EntranceHalfLaneSocketRows.Index := prodBitEncoding Table_entranceHalfLaneSocketRows N_entranceHalfLaneSocketRows

def halfLaneSocketProgram (dir : Bool) :
    Program (((List EntranceHalfLaneKey × List EntranceHalfLaneKey) × ℕ) × (ℕ × Bool))
      TemplateSocket (prodBitEncoding Index Entry_entranceHalfLaneSocketRows) Port := by
  let context := projectFirst Index Entry_entranceHalfLaneSocketRows
  let place := (projectSecond Table_entranceHalfLaneSocketRows N_entranceHalfLaneSocketRows).comp context
  let table := (projectFirst Table_entranceHalfLaneSocketRows N_entranceHalfLaneSocketRows).comp context
  let item := projectSecond Index Entry_entranceHalfLaneSocketRows
  let lane := (projectFirst N_entranceHalfLaneSocketRows B_entranceHalfLaneSocketRows).comp item
  let side := (projectSecond N_entranceHalfLaneSocketRows B_entranceHalfLaneSocketRows).comp item
  let key := place.fanout ((constant (prodBitEncoding Index Entry_entranceHalfLaneSocketRows) B_entranceHalfLaneSocketRows dir).fanout lane)
  exact entranceHalfLaneAddressProgram.comp (table.fanout (key.fanout side))

def halfLaneSocketWordProgram (dir : Bool) :
    Program (((List EntranceHalfLaneKey × List EntranceHalfLaneKey) × ℕ) × List Bool)
      (List TemplateSocket) (prodBitEncoding Index Word_entranceHalfLaneSocketRows) Col :=
  let indexed := (enumerateFramedList B_entranceHalfLaneSocketRows).comp (projectSecond Index Word_entranceHalfLaneSocketRows)
  (retainedWordRow (halfLaneSocketProgram dir)).comp ((projectFirst Index Word_entranceHalfLaneSocketRows).fanout indexed)

def halfLaneSocketPairProgram :
    Program ((List EntranceHalfLaneKey × List EntranceHalfLaneKey) × (ℕ × (List Bool × List Bool)))
      (List TemplateSocket × List TemplateSocket) (prodBitEncoding Table_entranceHalfLaneSocketRows (prodBitEncoding N_entranceHalfLaneSocketRows Bits_entranceHalfLaneSocketRows)) Pair_entranceHalfLaneSocketRows := by
  let table := projectFirst Table_entranceHalfLaneSocketRows (prodBitEncoding N_entranceHalfLaneSocketRows Bits_entranceHalfLaneSocketRows)
  let item := projectSecond Table_entranceHalfLaneSocketRows (prodBitEncoding N_entranceHalfLaneSocketRows Bits_entranceHalfLaneSocketRows)
  let context := table.fanout ((projectFirst N_entranceHalfLaneSocketRows Bits_entranceHalfLaneSocketRows).comp item)
  let words := (projectSecond N_entranceHalfLaneSocketRows Bits_entranceHalfLaneSocketRows).comp item
  let left := (projectFirst Word_entranceHalfLaneSocketRows Word_entranceHalfLaneSocketRows).comp words
  let right := (projectSecond Word_entranceHalfLaneSocketRows Word_entranceHalfLaneSocketRows).comp words
  exact ((halfLaneSocketWordProgram false).comp (context.fanout left)).fanout
    ((halfLaneSocketWordProgram true).comp (context.fanout right))

/-- Produce the literal forward socket lists of both directed halves. -/
def entranceHalfLaneSocketRowsProgram :
    Program ((List EntranceHalfLaneKey × List EntranceHalfLaneKey) × List (List Bool × List Bool))
      (List (List TemplateSocket × List TemplateSocket)) (prodBitEncoding Table_entranceHalfLaneSocketRows (listBitEncoding Bits_entranceHalfLaneSocketRows))
          (listBitEncoding Pair_entranceHalfLaneSocketRows) :=
  let table := projectFirst Table_entranceHalfLaneSocketRows (listBitEncoding Bits_entranceHalfLaneSocketRows)
  let words := projectSecond Table_entranceHalfLaneSocketRows (listBitEncoding Bits_entranceHalfLaneSocketRows)
  (retainedWordRow halfLaneSocketPairProgram).comp (table.fanout ((enumerateFramedList Bits_entranceHalfLaneSocketRows).comp words))

end SymPlGH.TwoSorted.NativeSourceOneRoster
