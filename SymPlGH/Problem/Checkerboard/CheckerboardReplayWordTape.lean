module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState

/-!
# Read the actual signed word tape of the replay core
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

set_option maxRecDepth 2350 in
/-- The polynomial-time program sending `core` to `core.words.1`. -/
def checkerboardReplayWordTapeProgram :
    Program (CheckerboardReplayState G k) AddressedWord (checkerboardReplayStateBits G k) addressedWordBits := by
  let names := listBitEncoding natBitEncoding
  let payments := listBitEncoding (checkerboardReplayPaymentBits G k)
  let encodedWords := prodBitEncoding checkerboardReplayWordsBits payments
  let body := projectSecond (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding checkerboardReplayHostsBits encodedWords)
  let wordPart := (projectSecond checkerboardReplayHostsBits encodedWords).comp body
  let pair := (projectFirst checkerboardReplayWordsBits payments).comp wordPart
  let carry := (projectFirst blackBigonStackFanCarryBits decoderStripPathsBits).comp pair
  let tape := (projectFirst (prodBitEncoding addressedWordBits names)
      (prodBitEncoding decoderStripPathsBits names)).comp carry
  exact (projectFirst addressedWordBits names).comp tape

/-- The word tape program reads the signed word tape of the replay state. -/
theorem checkerboardReplayWordTapeProgram_run (core : CheckerboardReplayState G k) :
    checkerboardReplayWordTapeProgram.run core = core.words.1 := rfl

end SymPlGH.Record
