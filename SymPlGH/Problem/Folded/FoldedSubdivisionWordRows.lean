module

public import SymPlGH.Source.Numeric.NumericSweptWireContactRows
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# The signed words of the measured subdivision sites

A wire's measured contacts and consecutive-piece midpoints all
read its original forward and mate addresses. The contact frames
bound both scans.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

/-- The original forward and backward addresses of one whole wire. -/
abbrev FoldedSubdivisionCupWords := ℕ × ℕ

/-- The bit encoding of `FoldedSubdivisionCupWords`, as pairs of `natBitEncoding` and
    `natBitEncoding`. -/
abbrev foldedSubdivisionCupWordsBits : BitEncoding FoldedSubdivisionCupWords :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- The original mate column, word directory and measured wire rows. -/
abbrev FoldedSubdivisionWordInput := (List ℕ × List ℕ) × List NumericSweptWireContactRow

abbrev N_foldedSubdivisionWordRows := natBitEncoding
abbrev FoldedSubdivisionWordRows.W := foldedSubdivisionCupWordsBits
open FoldedSubdivisionWordRows
abbrev FoldedSubdivisionWordRows.Maybe := optionBitEncoding W
abbrev FoldedSubdivisionWordRows.Directory := listBitEncoding N_foldedSubdivisionWordRows
abbrev FoldedSubdivisionWordRows.D := prodBitEncoding Directory Directory
abbrev FoldedSubdivisionWordRows.At := prodBitEncoding D N_foldedSubdivisionWordRows
abbrev FoldedSubdivisionWordRows.R := numericSweptWireContactRowBits
abbrev FoldedSubdivisionWordRows.Rows := listBitEncoding R
abbrev Gates_foldedSubdivisionWordRows := listBitEncoding (prodBitEncoding N_foldedSubdivisionWordRows N_foldedSubdivisionWordRows)
abbrev FoldedSubdivisionWordRows.Cups := listBitEncoding Maybe
abbrev FoldedSubdivisionWordRows.Blocks := prodBitEncoding Cups Cups

/-- The bit encoding of `FoldedSubdivisionWordInput`, as pairs of `D` and `Rows`. -/
abbrev foldedSubdivisionWordInputBits : BitEncoding FoldedSubdivisionWordInput :=
  prodBitEncoding D Rows

def numberedWireCupProgram : Program ((List ℕ × List ℕ) × ℕ) (Option FoldedSubdivisionCupWords) At Maybe := by
  let registers := projectFirst D N_foldedSubdivisionWordRows
  let mates := (projectFirst Directory Directory).comp registers
  let words := (projectSecond Directory Directory).comp registers
  let start := projectSecond D N_foldedSubdivisionWordRows
  let mate := (selectOptionalFramedList N_foldedSubdivisionWordRows).comp (start.fanout mates)
  let back := (optionGetD N_foldedSubdivisionWordRows 0).comp mate
  let first := (selectOptionalFramedList N_foldedSubdivisionWordRows).comp (start.fanout words)
  let last := (selectOptionalFramedList N_foldedSubdivisionWordRows).comp (back.fanout words)
  let available := (optionIsSome N_foldedSubdivisionWordRows).comp mate
  let edge := andBoolProgram.comp (((optionIsSome N_foldedSubdivisionWordRows).comp first).fanout ((optionIsSome N_foldedSubdivisionWordRows).comp last))
  let valid := andBoolProgram.comp (available.fanout edge)
  let read := (optionSome W).comp (((optionGetD N_foldedSubdivisionWordRows 0).comp first).fanout ((optionGetD N_foldedSubdivisionWordRows 0).comp last))
  exact (selectByBool Maybe).comp (valid.fanout (read.fanout (constant At Maybe none)))

def numberedWireCupRows :
    Program ((List ℕ × List ℕ) × NumericSweptWireContactRow)
      (List (Option FoldedSubdivisionCupWords) × List (Option FoldedSubdivisionCupWords))
      (prodBitEncoding D R) Blocks := by
  let registers := projectFirst D R
  let row := projectSecond D R
  let read := numberedWireCupProgram.comp (registers.fanout ((projectFirst N_foldedSubdivisionWordRows Gates_foldedSubdivisionWordRows).comp row))
  let contacts := (retainedWordRow (projectFirst Maybe (prodBitEncoding N_foldedSubdivisionWordRows N_foldedSubdivisionWordRows))).comp
    (read.fanout ((projectSecond N_foldedSubdivisionWordRows Gates_foldedSubdivisionWordRows).comp row))
  exact contacts.fanout ((consFramedList Maybe).comp (read.fanout contacts))

/-- Print all cut-site cups and all piece-midpoint cups in the
numbered subdivision's two consecutive suffixes. -/
def foldedSubdivisionWordRowsProgram :
    Program FoldedSubdivisionWordInput (List (Option FoldedSubdivisionCupWords) ×
      List (Option FoldedSubdivisionCupWords)) foldedSubdivisionWordInputBits Blocks := by
  let localRows := retainedWordRow numberedWireCupRows
  let cuts := (flattenFramedList Maybe).comp (mapFramedList (projectFirst Cups Cups))
  let pieces := (flattenFramedList Maybe).comp (mapFramedList (projectSecond Cups Cups))
  exact (cuts.fanout pieces).comp localRows

end SymPlGH.Record
