module

public import SymPlGH.Problem.Original.OriginalDecoderOwnerRows
public import SymPlGH.Problem.Folded.FoldedDecoderWordAppend

/-!
# Bind the physical ports of the decoder born at a fold
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2450

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_appendDecoderOccurrenceSeat := natBitEncoding
abbrev AppendDecoderOccurrenceSeat.Labels := listBitEncoding N_appendDecoderOccurrenceSeat
open AppendDecoderOccurrenceSeat
abbrev AppendDecoderOccurrenceSeat.Occ := listBitEncoding labelOccurrenceBits
abbrev B_appendDecoderOccurrenceSeat := originalDecoderOccurrencesBits
abbrev W_appendDecoderOccurrenceSeat := addressedWordBits
abbrev AppendDecoderOccurrenceSeat.Args := prodBitEncoding B_appendDecoderOccurrenceSeat (prodBitEncoding W_appendDecoderOccurrenceSeat Labels)

def decoderSeatLabelsProgram : Program (ℕ × List ℕ) (List LabelOccurrence)
    (prodBitEncoding N_appendDecoderOccurrenceSeat Labels) Occ := by
  let item := prodBitEncoding N_appendDecoderOccurrenceSeat (prodBitEncoding N_appendDecoderOccurrenceSeat N_appendDecoderOccurrenceSeat)
  let address := projectFirst N_appendDecoderOccurrenceSeat (prodBitEncoding N_appendDecoderOccurrenceSeat N_appendDecoderOccurrenceSeat)
  let index := (projectFirst N_appendDecoderOccurrenceSeat N_appendDecoderOccurrenceSeat).comp (projectSecond N_appendDecoderOccurrenceSeat (prodBitEncoding N_appendDecoderOccurrenceSeat N_appendDecoderOccurrenceSeat))
  let label := (projectSecond N_appendDecoderOccurrenceSeat N_appendDecoderOccurrenceSeat).comp (projectSecond N_appendDecoderOccurrenceSeat (prodBitEncoding N_appendDecoderOccurrenceSeat N_appendDecoderOccurrenceSeat))
  let entry : Program (ℕ × (ℕ × ℕ)) LabelOccurrence item labelOccurrenceBits :=
    (address.fanout index).fanout label
  exact (retainedWordRow entry).comp
    ((projectFirst N_appendDecoderOccurrenceSeat Labels).fanout ((enumerateFramedList N_appendDecoderOccurrenceSeat).comp (projectSecond N_appendDecoderOccurrenceSeat Labels)))

/-- Put the supplied physical port labels at the decoder's new
word address. The actual predecessor tape bounds the intervening
empty rows. -/
def appendDecoderOccurrenceSeatProgram :
    Program (OriginalDecoderOccurrences × AddressedWord × List ℕ) OriginalDecoderOccurrences Args B_appendDecoderOccurrenceSeat := by
  let prior := projectFirst B_appendDecoderOccurrenceSeat (prodBitEncoding W_appendDecoderOccurrenceSeat Labels)
  let data := projectSecond B_appendDecoderOccurrenceSeat (prodBitEncoding W_appendDecoderOccurrenceSeat Labels)
  let words := (projectFirst W_appendDecoderOccurrenceSeat Labels).comp data
  let labels := (projectSecond W_appendDecoderOccurrenceSeat Labels).comp data
  let oldCount := (lengthFramedList Occ).comp prior
  let newAddress := (lengthFramedList addressedWordRowBits).comp words
  let missing := (dropVariableFramedList addressedWordRowBits).comp (oldCount.fanout words)
  let empty := (mapFramedList (constant addressedWordRowBits Occ [])).comp missing
  let seats := decoderSeatLabelsProgram.comp (newAddress.fanout labels)
  exact (appendSingletonFramedList Occ).comp (((appendFramedList Occ).comp (prior.fanout empty)).fanout seats)

end SymPlGH.Record
