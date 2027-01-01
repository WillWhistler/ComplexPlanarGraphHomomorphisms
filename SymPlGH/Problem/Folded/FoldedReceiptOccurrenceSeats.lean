module

public import SymPlGH.Problem.AppendDecoderOccurrenceSeat
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldReceiptRead
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Read the born decoder's occurrence block at its paid handle
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2750

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

abbrev N_foldedReceiptOccurrenceSeats := natBitEncoding
abbrev B_foldedReceiptOccurrenceSeats := originalDecoderOccurrencesBits
abbrev W_foldedReceiptOccurrenceSeats := addressedWordBits
abbrev Key_foldedReceiptOccurrenceSeats := checkerboardReplayOpenFoldReceiptBits
abbrev FoldedReceiptOccurrenceSeats.Labels := listBitEncoding N_foldedReceiptOccurrenceSeats
open FoldedReceiptOccurrenceSeats

/-- The input of the decoder seat reader. -/
abbrev FoldedDecoderSeatInput := OriginalDecoderOccurrences ×
    (AddressedWord × (CheckerboardReplayOpenFoldReceipt × List ℕ))
/-- The bit encoding of `FoldedDecoderSeatInput`. -/
abbrev foldedDecoderSeatInputBits : BitEncoding FoldedDecoderSeatInput :=
  prodBitEncoding B_foldedReceiptOccurrenceSeats (prodBitEncoding W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels))

variable {l r : ℕ} {P : Presentation l r}

abbrev FoldedReceiptOccurrenceSeats.Paid := NativeFoldedDecoder.receiptBits P

def placedFoldedDecoderSeatProgram :
    Program (NativeFoldedDecoder.Receipt P × FoldedDecoderSeatInput) OriginalDecoderOccurrences
      (prodBitEncoding (Paid (P := P)) foldedDecoderSeatInputBits) B_foldedReceiptOccurrenceSeats := by
  let input := prodBitEncoding (Paid (P := P)) foldedDecoderSeatInputBits
  let receipt := projectFirst (Paid (P := P)) foldedDecoderSeatInputBits
  let argument := projectSecond (Paid (P := P)) foldedDecoderSeatInputBits
  let original := (projectFirst B_foldedReceiptOccurrenceSeats (prodBitEncoding W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels))).comp argument
  let rest := (projectSecond B_foldedReceiptOccurrenceSeats (prodBitEncoding W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels))).comp argument
  let word := (projectFirst W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels)).comp rest
  let chosen := (projectSecond W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels)).comp rest
  let labels := (projectSecond Key_foldedReceiptOccurrenceSeats Labels).comp chosen
  let key := (projectFirst Key_foldedReceiptOccurrenceSeats Labels).comp chosen
  let address := ((projectSecond N_foldedReceiptOccurrenceSeats N_foldedReceiptOccurrenceSeats).comp (projectFirst (prodBitEncoding N_foldedReceiptOccurrenceSeats N_foldedReceiptOccurrenceSeats) NativeFoldedDecoder.keyBits)).comp key
  let before := (takeFramedList addressedWordRowBits).comp (address.fanout word)
  let add := appendDecoderOccurrenceSeatProgram.comp (original.fanout (before.fanout labels))
  let p : Program (NativeFoldedDecoder.Receipt P × FoldedDecoderSeatInput) (Option ℕ) input (optionBitEncoding N_foldedReceiptOccurrenceSeats) :=
    ((projectFirst (optionBitEncoding N_foldedReceiptOccurrenceSeats) _).comp receipt)
  let occupied := (optionIsSome N_foldedReceiptOccurrenceSeats).comp p
  exact (selectByBool B_foldedReceiptOccurrenceSeats).comp (occupied.fanout (add.fanout original))

variable (decode : Program CheckerboardReplayOpenFoldReceipt (Option (NativeFoldedDecoder.Receipt P))
    Key_foldedReceiptOccurrenceSeats (optionBitEncoding (Paid (P := P))))
  (fallback : NativeFoldedDecoder.Receipt P)

/-- A constant decoder retains the occurrence directory. A born
decoder receives exactly its occupied indexed ports. -/
def foldedReceiptOccurrenceSeatsProgram :
    Program FoldedDecoderSeatInput (Option OriginalDecoderOccurrences) foldedDecoderSeatInputBits
      (optionBitEncoding B_foldedReceiptOccurrenceSeats) := by
  let has := (projectFirst Key_foldedReceiptOccurrenceSeats Labels).comp ((projectSecond W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels)).comp
    (projectSecond B_foldedReceiptOccurrenceSeats (prodBitEncoding W_foldedReceiptOccurrenceSeats (prodBitEncoding Key_foldedReceiptOccurrenceSeats Labels))))
  let paid := decode.comp has
  let add := (optionSome B_foldedReceiptOccurrenceSeats).comp (placedFoldedDecoderSeatProgram (P := P))
  exact (bindOptionWithRetained add fallback).comp (paid.fanout (Program.identity foldedDecoderSeatInputBits))

end SymPlGH.Record
