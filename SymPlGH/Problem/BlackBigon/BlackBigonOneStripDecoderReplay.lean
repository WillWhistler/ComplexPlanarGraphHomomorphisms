module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanRead
public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripReplay

/-!
# Write the addressed reverse strip visits on the retained decoders

The actual wrapped corner selects the old COPY fan. Its decoder
ports extend their existing paths by visits of the same registered
whole word, numbered in the printed physical order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_blackBigonOneStripDecoderReplay := natBitEncoding
abbrev BlackBigonOneStripDecoderReplay.Names := listBitEncoding N_blackBigonOneStripDecoderReplay
open BlackBigonOneStripDecoderReplay
abbrev BlackBigonOneStripDecoderReplay.Paths := decoderStripPathsBits
abbrev BlackBigonOneStripDecoderReplay.Fan := prodBitEncoding (prodBitEncoding liveHostProjectorMarkBits rootRosterBits)
  (prodBitEncoding fieldedCheckerboardStepBits N_blackBigonOneStripDecoderReplay)
abbrev Request_blackBigonOneStripDecoderReplay := prodBitEncoding Paths (prodBitEncoding Names N_blackBigonOneStripDecoderReplay)
abbrev Input_blackBigonOneStripDecoderReplay := prodBitEncoding Fan Request_blackBigonOneStripDecoderReplay
abbrev Output_blackBigonOneStripDecoderReplay := prodBitEncoding Paths Names

/-- The physical port word is filtered only after the original
anchored rotation and paid retirement have been read. -/
def blackBigonOneStripDecoderFanProgram : Program BlackBigonOneStripFanInput (List ℕ) Fan Names :=
  (mapFramedList (projectSecond boolBitEncoding N_blackBigonOneStripDecoderReplay)).comp
    ((filterFramedList (projectFirst boolBitEncoding N_blackBigonOneStripDecoderReplay)).comp blackBigonOneStripFanProgram)

/-- The input of the one-strip decoder replay. -/
abbrev BlackBigonOneStripDecoderReplayInput := BlackBigonOneStripFanInput × (DecoderStripPaths × (List ℕ × ℕ))

/-- Retrieve the original strip's signed word handle from the
registry and visit it once on each printed decoder leg. -/
def blackBigonOneStripDecoderReplayProgram : Program BlackBigonOneStripDecoderReplayInput
    (Option (DecoderStripPaths × List ℕ)) Input_blackBigonOneStripDecoderReplay (optionBitEncoding Output_blackBigonOneStripDecoderReplay) := by
  let visits := blackBigonOneStripDecoderFanProgram.comp (projectFirst Fan Request_blackBigonOneStripDecoderReplay)
  let request := projectSecond Fan Request_blackBigonOneStripDecoderReplay
  let paths := (projectFirst Paths (prodBitEncoding Names N_blackBigonOneStripDecoderReplay)).comp request
  let entry := (projectSecond Paths (prodBitEncoding Names N_blackBigonOneStripDecoderReplay)).comp request
  let words := (projectFirst Names N_blackBigonOneStripDecoderReplay).comp entry
  let source := (projectSecond Names N_blackBigonOneStripDecoderReplay).comp entry
  let handle := (selectOptionalFramedList N_blackBigonOneStripDecoderReplay).comp (source.fanout words)
  let replay := decoderFanStripReplayProgram.comp (visits.fanout (paths.fanout
    (words.fanout ((optionGetD N_blackBigonOneStripDecoderReplay 0).comp handle))))
  let out := optionBitEncoding Output_blackBigonOneStripDecoderReplay
  exact (selectByBool out).comp (((optionIsSome N_blackBigonOneStripDecoderReplay).comp handle).fanout
    (((optionSome Output_blackBigonOneStripDecoderReplay).comp replay).fanout (constant Input_blackBigonOneStripDecoderReplay out none)))

attribute [local irreducible] decoderFanStripReplayProgram blackBigonOneStripDecoderFanProgram

end SymPlGH.Record
