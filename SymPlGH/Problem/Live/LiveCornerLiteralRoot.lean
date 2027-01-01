module

public import SymPlGH.Problem.Live.LiveCornerLayoutRefresh
public import SymPlGH.Problem.Live.LiveHostReferenceCensus
public import SymPlGH.Problem.AddressedPostorderTape
public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree

/-!
# Read a literal COPY root at its original live flag

The layout uses the current root roster and the two placed strip
path tables. It can be read at any original flag in the resolved
host, including a flag inside a previously saved passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_liveCornerLiteralRoot := natBitEncoding
abbrev LiveCornerLiteralRoot.Mark := liveHostProjectorMarkBits
open LiveCornerLiteralRoot
abbrev LiveCornerLiteralRoot.Token := archivedHostTokenBits
abbrev LiveCornerLiteralRoot.Tape := listBitEncoding Token
private abbrev Socket := checkerboardSocketPairBits
abbrev Data_liveCornerLiteralRoot := liveCornerLayoutInputBits
abbrev Context_liveCornerLiteralRoot := prodBitEncoding N_liveCornerLiteralRoot Data_liveCornerLiteralRoot
abbrev Input_liveCornerLiteralRoot := prodBitEncoding Context_liveCornerLiteralRoot Mark

/-- The input of the literal root reader. -/
abbrev LiveCornerLiteralRootInput := ℕ × LiveCornerLayoutInput
/-- The bit encoding of `LiveCornerLiteralRootInput`. -/
abbrev liveCornerLiteralRootInputBits : BitEncoding LiveCornerLiteralRootInput := Context_liveCornerLiteralRoot

/-- The placed COPY root at the emitted original flag has a
literal tape, with every old strip at its physical address. -/
def liveCornerLiteralRootProgram : Program (LiveCornerLiteralRootInput × LiveHostProjectorMark)
    (List ArchivedHostToken) Input_liveCornerLiteralRoot Tape :=
  let source := projectFirst Context_liveCornerLiteralRoot Mark
  let mark := projectSecond Context_liveCornerLiteralRoot Mark
  let number := (projectSecond boolBitEncoding N_liveCornerLiteralRoot).comp mark
  let site := checkerboardBlackSocketPairProgram.comp (((projectFirst N_liveCornerLiteralRoot Data_liveCornerLiteralRoot).comp source).fanout number)
  let layout := liveCornerLayoutAtProgram.comp (((projectSecond N_liveCornerLiteralRoot Data_liveCornerLiteralRoot).comp source).fanout site)
  (AddressedPostorder.resolveRowProgram Token).comp
    ((constant Input_liveCornerLiteralRoot (listBitEncoding Tape) []).fanout (archivedHostLocalSlotProgram.comp layout))

attribute [local irreducible] liveCornerLayoutAtProgram archivedHostLocalSlotProgram

end SymPlGH.Record
