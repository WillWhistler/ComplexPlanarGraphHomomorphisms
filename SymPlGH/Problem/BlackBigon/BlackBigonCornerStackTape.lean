module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackFold
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Write the fully opened row at an original wrapped flag

The registry contains both displayed visits of each original
strip. The control token and all the old choices are kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackBigonCornerStackTape := natBitEncoding
abbrev BlackBigonCornerStackTape.Names := listBitEncoding N_blackBigonCornerStackTape
open BlackBigonCornerStackTape
abbrev BlackBigonCornerStackTape.Token := projectedHostTokenBits
abbrev BlackBigonCornerStackTape.Tape := listBitEncoding Token
abbrev BlackBigonCornerStackTape.Mark := liveHostProjectorMarkBits
abbrev BlackBigonCornerStackTape.Host := prodBitEncoding Mark Tape
abbrev BlackBigonCornerStackTape.Visit := prodBitEncoding N_blackBigonCornerStackTape N_blackBigonCornerStackTape
abbrev BlackBigonCornerStackTape.Visits := listBitEncoding Visit
abbrev BlackBigonCornerStackTape.Arcs := prodBitEncoding Tape Tape
abbrev Rows_blackBigonCornerStackTape := listBitEncoding projectedHostPositionedStepBits
abbrev BlackBigonCornerStackTape.Window := projectedHostWindowBits
abbrev BlackBigonCornerStackTape.Read := projectedHostCornerReadBits
private abbrev State := blackBigonStackStateBits
private abbrev Frames := listBitEncoding blackBigonStackFrameBits
abbrev Input_blackBigonCornerStackTape := prodBitEncoding Host Names

/-- The output of the corner stack tape writer. -/
abbrev BlackBigonStackTapeOutput := List ℕ × (List ProjectedHostToken × List (ℕ × ℕ))
/-- The bit encoding of `BlackBigonStackTapeOutput`. -/
abbrev blackBigonStackTapeOutputBits : BitEncoding BlackBigonStackTapeOutput :=
    prodBitEncoding Names (prodBitEncoding Tape Visits)

def aliasHandlesProgram : Program (List ℕ × (ℕ × ℕ)) (List ℕ) (prodBitEncoding Names Visit) Names := by
  let address := (projectFirst N_blackBigonCornerStackTape N_blackBigonCornerStackTape).comp (projectSecond Names Visit)
  let actual := (selectFramedListGetD N_blackBigonCornerStackTape 0).comp (address.fanout (projectFirst Names Visit))
  let one := (singletonFramedList N_blackBigonCornerStackTape).comp actual
  exact (appendFramedList N_blackBigonCornerStackTape).comp (one.fanout one)

/-- Separate a complete path from its original vertex and write
both occupied projections without constructing the carrier basis. -/
def blackBigonStackTapeProgram : Program ((LiveHostProjectorMark × List ProjectedHostToken) × List ℕ)
    (Option BlackBigonStackTapeOutput) Input_blackBigonCornerStackTape (optionBitEncoding blackBigonStackTapeOutputBits) := by
  let host := projectFirst Host Names
  let registry := projectSecond Host Names
  let tape := (projectSecond Mark Tape).comp host
  let reopened := projectedHostCornerReopenProgram.comp host
  let read := (optionGetD Read ((0,0),[])).comp reopened
  let position := (projectFirst N_blackBigonCornerStackTape N_blackBigonCornerStackTape).comp ((projectFirst Window Rows_blackBigonCornerStackTape).comp read)
  let token := (selectFramedListGetD Token (.inl (none,[]))).comp (position.fanout tape)
  let rows := (projectSecond Window Rows_blackBigonCornerStackTape).comp read
  let frames := (reverseFramedList blackBigonStackFrameBits).comp
    ((retainedWordRow blackBigonStackFrameProgram).comp (tape.fanout rows))
  let base := (lengthFramedList N_blackBigonCornerStackTape).comp registry
  let seed := base.fanout (constant Input_blackBigonCornerStackTape (prodBitEncoding Arcs Visits)
    (([.inl (none,[])],[.inl (none,[])]),[]))
  let state := blackBigonStackFoldProgram.comp (seed.fanout frames)
  let parts := (projectSecond N_blackBigonCornerStackTape (prodBitEncoding Arcs Visits)).comp state
  let branches := (projectFirst Arcs Visits).comp parts
  let first := (projectFirst Tape Tape).comp branches
  let last := (projectSecond Tape Tape).comp branches
  let visits := (projectSecond Arcs Visits).comp parts
  let added := (flattenFramedList N_blackBigonCornerStackTape).comp ((retainedWordRow aliasHandlesProgram).comp (registry.fanout visits))
  let after := (appendFramedList N_blackBigonCornerStackTape).comp (registry.fanout added)
  let append := appendFramedList Token
  let flag := (singletonFramedList Token).comp token
  let products := constant Input_blackBigonCornerStackTape Tape [.inr (.inr ((),[])),.inr (.inr ((),[]))]
  let opened := append.comp (first.fanout (append.comp (flag.fanout (append.comp (last.fanout products)))))
  let out := optionBitEncoding blackBigonStackTapeOutputBits
  let result := (optionSome blackBigonStackTapeOutputBits).comp (after.fanout (opened.fanout visits))
  exact (selectByBool out).comp (((optionIsSome Read).comp reopened).fanout
    (result.fanout (constant Input_blackBigonCornerStackTape out none)))

attribute [local irreducible] projectedHostCornerReopenProgram blackBigonStackFrameProgram
  blackBigonStackFoldProgram aliasHandlesProgram

attribute [local irreducible] blackBigonStackTapeProgram

end SymPlGH.Record
