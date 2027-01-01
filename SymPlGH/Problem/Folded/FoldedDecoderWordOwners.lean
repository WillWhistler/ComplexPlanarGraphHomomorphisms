module

public import SymPlGH.Problem.AppendDecoderOccurrenceSeat
public import SymPlGH.Problem.Folded.FoldedReceiptOccurrenceSeats
public import SymPlGH.Problem.CompiledWordOwnerRead

/-!
# Install the paid folded decoder on the common word owner tape
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2750

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {Kind : Type} {a w cols count l r : ℕ} {P : Presentation l r}
  (kindBits : BitEncoding Kind) (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (routes : Fin count → Bool → WordBlockRoute cols)

abbrev B_foldedDecoderWordOwners := originalDecoderOccurrencesBits
abbrev R_foldedDecoderWordOwners := foldedDecoderSeatInputBits
abbrev FoldedDecoderWordOwners.Paid := NativeFoldedDecoder.receiptBits P
open FoldedDecoderWordOwners
abbrev W_foldedDecoderWordOwners := addressedWordBits

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Reply" => prodBitEncoding B_foldedDecoderWordOwners Registry
local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram routes
local notation "Strip" => addressedWordStripRosterProgram kindBits B_foldedDecoderWordOwners kinds ports (Letter) (Route)
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits B_foldedDecoderWordOwners kinds ports (Letter) (Route)

variable (decode : Program CheckerboardReplayOpenFoldReceipt (Option (NativeFoldedDecoder.Receipt P))
    checkerboardReplayOpenFoldReceiptBits (optionBitEncoding (Paid (P := P))))
  (fallback : NativeFoldedDecoder.Receipt P)

/-- Record the paid decoder's occurrence data first. Existing
bindings and earlier raw rows are retained when installing the
word suffix of the measured successor. -/
def foldedDecoderWordOwnersProgram (column : Fin cols) :
    Program (WordOwnerRegistry Kind a w cols × FoldedDecoderSeatInput)
      (Option (OriginalDecoderOccurrences × WordOwnerRegistry Kind a w cols))
      (prodBitEncoding Registry R_foldedDecoderWordOwners) (optionBitEncoding (Reply)) := by
  let old := projectFirst Registry R_foldedDecoderWordOwners
  let read := projectSecond Registry R_foldedDecoderWordOwners
  let chart := (foldedReceiptOccurrenceSeatsProgram decode fallback).comp read
  let localIn := prodBitEncoding B_foldedDecoderWordOwners (prodBitEncoding Registry W_foldedDecoderWordOwners)
  let binding := projectFirst B_foldedDecoderWordOwners (prodBitEncoding Registry W_foldedDecoderWordOwners)
  let pair := projectSecond B_foldedDecoderWordOwners (prodBitEncoding Registry W_foldedDecoderWordOwners)
  let previous := (projectFirst Registry W_foldedDecoderWordOwners).comp pair
  let next := ((projectFirst W_foldedDecoderWordOwners (prodBitEncoding checkerboardReplayOpenFoldReceiptBits
      (listBitEncoding natBitEncoding))).comp
    (projectSecond B_foldedDecoderWordOwners (prodBitEncoding W_foldedDecoderWordOwners (prodBitEncoding checkerboardReplayOpenFoldReceiptBits
      (listBitEncoding natBitEncoding))))).comp read
  let write := (Append column).comp (previous.fanout (binding.fanout ((projectSecond Registry W_foldedDecoderWordOwners).comp pair)))
  let keep : Program (OriginalDecoderOccurrences × (WordOwnerRegistry Kind a w cols × AddressedWord))
    (Option (OriginalDecoderOccurrences × WordOwnerRegistry Kind a w cols)) localIn (optionBitEncoding (Reply)) :=
    (optionSome (Reply)).comp (binding.fanout write)
  exact (bindOptionWithRetained keep []).comp (chart.fanout (old.fanout next))

end SymPlGH.Record
