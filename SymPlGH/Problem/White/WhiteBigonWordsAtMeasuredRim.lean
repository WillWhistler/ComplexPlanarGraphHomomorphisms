module

public import SymPlGH.Problem.White.WhiteBigonClearedBankWords
public import SymPlGH.Problem.Swept.SweptSharedRimBankProgram

/-!
# Read both whole-bank handles from the original numbered rim

The output keeps the right-bank port order. The incoming bank
reads the actual mates of the left dual ports in reverse order.
Both use the same live word directory and retained mate row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_whiteBigonWordsAtMeasuredRim := natBitEncoding
abbrev W_whiteBigonWordsAtMeasuredRim := addressedWordBits
abbrev WhiteBigonWordsAtMeasuredRim.Names := listBitEncoding N_whiteBigonWordsAtMeasuredRim
open WhiteBigonWordsAtMeasuredRim
abbrev WhiteBigonWordsAtMeasuredRim.Seed := prodBitEncoding W_whiteBigonWordsAtMeasuredRim N_whiteBigonWordsAtMeasuredRim
abbrev WhiteBigonWordsAtMeasuredRim.Directory := prodBitEncoding Names Names
abbrev Prior := prodBitEncoding Seed Directory
abbrev WhiteBigonWordsAtMeasuredRim.Rim := prodBitEncoding (prodBitEncoding N_whiteBigonWordsAtMeasuredRim N_whiteBigonWordsAtMeasuredRim) (listBitEncoding Names)
abbrev Input_whiteBigonWordsAtMeasuredRim := prodBitEncoding Prior Rim

/-- Use the original rim's two printed blocks and the current
mate and word-address rows to name the actual bank words. -/
def whiteBigonWordsAtMeasuredRimProgram :
    Program (((AddressedWord × ℕ) × (List ℕ × List ℕ)) × ((ℕ × ℕ) × List (List ℕ)))
      (AddressedWord × (ℕ × ℕ)) Input_whiteBigonWordsAtMeasuredRim (prodBitEncoding W_whiteBigonWordsAtMeasuredRim (prodBitEncoding N_whiteBigonWordsAtMeasuredRim N_whiteBigonWordsAtMeasuredRim)) := by
  let before := projectFirst Prior Rim
  let start := (projectFirst Seed Directory).comp before
  let rows := (projectSecond Seed Directory).comp before
  let mates := (projectFirst Names Names).comp rows
  let names := (projectSecond Names Names).comp rows
  let banks := (numberedRimBankProgram N_whiteBigonWordsAtMeasuredRim).comp (projectSecond Prior Rim)
  let output := (projectFirst Names Names).comp banks
  let dual := (projectSecond Names Names).comp banks
  let reverse := (reverseFramedList N_whiteBigonWordsAtMeasuredRim).comp dual
  let address := (projectSecond Names N_whiteBigonWordsAtMeasuredRim).fanout (projectFirst Names N_whiteBigonWordsAtMeasuredRim)
  let readAddress := (selectFramedListGetD N_whiteBigonWordsAtMeasuredRim 0).comp address
  let getRow := retainedWordRow readAddress
  let incoming := getRow.comp (names.fanout (getRow.comp (mates.fanout reverse)))
  let outgoing := getRow.comp (names.fanout output)
  exact addressedWhiteBigonClearedBankWordsProgram.comp (start.fanout (incoming.fanout outgoing))

end SymPlGH.Record
