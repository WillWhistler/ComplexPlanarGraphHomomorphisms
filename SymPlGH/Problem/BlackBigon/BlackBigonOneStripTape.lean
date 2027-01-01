module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripCut
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedArcTapes

/-!
# Emit the two strip visits from one original registered word

The old word table supplies both visits. The result records their
two fresh indices with the original strip number for the common
interior seam read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackBigonOneStripTape := natBitEncoding
abbrev BlackBigonOneStripTape.Hints := listBitEncoding unitBitEncoding
open BlackBigonOneStripTape
abbrev BlackBigonOneStripTape.Token := projectedHostTokenBits
abbrev BlackBigonOneStripTape.Tape := listBitEncoding Token
abbrev BlackBigonOneStripTape.Factors := listBitEncoding Tape
abbrev BlackBigonOneStripTape.Sides := prodBitEncoding Factors Factors
abbrev BlackBigonOneStripTape.Names := listBitEncoding N_blackBigonOneStripTape
abbrev BlackBigonOneStripTape.Registry := prodBitEncoding N_blackBigonOneStripTape Names
abbrev Flag_blackBigonOneStripTape := prodBitEncoding Hints Tape
abbrev BlackBigonOneStripTape.Parts := prodBitEncoding Sides (prodBitEncoding Sides Flag_blackBigonOneStripTape)
abbrev Input_blackBigonOneStripTape := prodBitEncoding Registry Parts
abbrev BlackBigonOneStripTape.Locations := prodBitEncoding N_blackBigonOneStripTape (prodBitEncoding N_blackBigonOneStripTape N_blackBigonOneStripTape)
abbrev Output_blackBigonOneStripTape := prodBitEncoding Names (prodBitEncoding Tape Locations)

/-- The factors of a strip: two lists of token words. -/
abbrev BlackBigonOneStripFactors := List (List ProjectedHostToken) × List (List ProjectedHostToken)

/-- The input of the one-strip tape writer. -/
abbrev BlackBigonOneStripTapeInput := (ℕ × List ℕ) ×
  (BlackBigonOneStripFactors × (BlackBigonOneStripFactors × (List Unit × List ProjectedHostToken)))

/-- The output of the one-strip tape writer. -/
abbrev BlackBigonOneStripTapeOutput := List ℕ × (List ProjectedHostToken × (ℕ × (ℕ × ℕ)))

def stripVisitTokenProgram : Program (ℕ × List Unit) ProjectedHostToken (prodBitEncoding N_blackBigonOneStripTape Hints) Token :=
  (sumInr (prodBitEncoding (optionBitEncoding projectedHostLeafBits) Hints)
    (sumBitEncoding (prodBitEncoding N_blackBigonOneStripTape Hints) (prodBitEncoding unitBitEncoding Hints))).comp
      (sumInl (prodBitEncoding N_blackBigonOneStripTape Hints) (prodBitEncoding unitBitEncoding Hints))

/-- The two placed arcs receive neighboring strip visit numbers.
The colour change on the old COPY stem uses the recorded source. -/
def blackBigonOneStripTapeProgram : Program BlackBigonOneStripTapeInput
    (Option BlackBigonOneStripTapeOutput) Input_blackBigonOneStripTape (optionBitEncoding Output_blackBigonOneStripTape) := by
  let reg := projectFirst Registry Parts
  let source := (projectFirst N_blackBigonOneStripTape Names).comp reg
  let words := (projectSecond N_blackBigonOneStripTape Names).comp reg
  let first := (lengthFramedList N_blackBigonOneStripTape).comp words
  let second := successor.comp first
  let valid := lessThan.comp (source.fanout first)
  let handle := (selectFramedListGetD N_blackBigonOneStripTape 0).comp (source.fanout words)
  let both := (consFramedList N_blackBigonOneStripTape).comp (handle.fanout ((singletonFramedList N_blackBigonOneStripTape).comp handle))
  let newWords := (appendFramedList N_blackBigonOneStripTape).comp (words.fanout both)
  let parts := projectSecond Registry Parts
  let outside := (projectFirst Sides (prodBitEncoding Sides Flag_blackBigonOneStripTape)).comp parts
  let rest := (projectSecond Sides (prodBitEncoding Sides Flag_blackBigonOneStripTape)).comp parts
  let inside := (projectFirst Sides Flag_blackBigonOneStripTape).comp rest
  let flag := (projectSecond Sides Flag_blackBigonOneStripTape).comp rest
  let hints := (projectFirst Hints Tape).comp flag
  let corner := (projectSecond Hints Tape).comp flag
  let wrap (i : Program BlackBigonOneStripTapeInput ℕ Input_blackBigonOneStripTape N_blackBigonOneStripTape)
      (t : Program BlackBigonOneStripTapeInput (List (List ProjectedHostToken)) Input_blackBigonOneStripTape Factors) :=
    let visit := (singletonFramedList Token).comp (stripVisitTokenProgram.comp (i.fanout hints))
    (appendFramedList Token).comp ((projectedProductTapeProgram.comp t).fanout visit)
  let left := wrap first ((projectFirst Factors Factors).comp inside)
  let right := wrap second ((projectSecond Factors Factors).comp inside)
  let exteriorBefore := (projectFirst Factors Factors).comp outside
  let exteriorAfter := (projectSecond Factors Factors).comp outside
  let tail := (consFramedList Tape).comp (right.fanout exteriorAfter)
  let middle := (consFramedList Tape).comp (corner.fanout tail)
  let body := (consFramedList Tape).comp (left.fanout middle)
  let projected := projectedProductTapeProgram.comp ((appendFramedList Tape).comp (exteriorBefore.fanout body))
  let printed := newWords.fanout (projected.fanout (source.fanout (first.fanout second)))
  let out := optionBitEncoding Output_blackBigonOneStripTape
  exact (selectByBool out).comp (valid.fanout (((optionSome Output_blackBigonOneStripTape).comp printed).fanout (constant Input_blackBigonOneStripTape out none)))

attribute [local irreducible] projectedProductTapeProgram

end SymPlGH.Record
