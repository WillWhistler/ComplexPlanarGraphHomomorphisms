module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterFold
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedSuccessor

/-!
# Graft the original grouped handles using the folded root paths

The measured visit fold supplies the current paid word, both path
banks and the refreshed corner word bindings. The numbered host
retirement consumes those same paths at the existing root sockets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonStackFanRootHandoff := natBitEncoding
abbrev Names_blackBigonStackFanRootHandoff := listBitEncoding N_blackBigonStackFanRootHandoff
abbrev Pair_blackBigonStackFanRootHandoff := prodBitEncoding N_blackBigonStackFanRootHandoff N_blackBigonStackFanRootHandoff
private abbrev Group := prodBitEncoding addressedWordBits Pair_blackBigonStackFanRootHandoff
abbrev BlackBigonStackFanRootHandoff.Step := fieldedCheckerboardStepBits
open BlackBigonStackFanRootHandoff
abbrev Roots_blackBigonStackFanRootHandoff := rootRosterBits
abbrev BlackBigonStackFanRootHandoff.Clock := prodBitEncoding Step (prodBitEncoding Roots_blackBigonStackFanRootHandoff N_blackBigonStackFanRootHandoff)
abbrev State_blackBigonStackFanRootHandoff := boundHostStateBits
abbrev BlackBigonStackFanRootHandoff.Layouts := liveHostSlotDirectoryBits
abbrev Path_blackBigonStackFanRootHandoff := decoderStripPathsBits
abbrev BlackBigonStackFanRootHandoff.Paths := prodBitEncoding Path_blackBigonStackFanRootHandoff Path_blackBigonStackFanRootHandoff
abbrev Row_blackBigonStackFanRootHandoff := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_blackBigonStackFanRootHandoff := listBitEncoding Row_blackBigonStackFanRootHandoff
abbrev BlackBigonStackFanRootHandoff.Banks := prodBitEncoding Rows_blackBigonStackFanRootHandoff Rows_blackBigonStackFanRootHandoff
abbrev BlackBigonStackFanRootHandoff.Before := prodBitEncoding State_blackBigonStackFanRootHandoff (prodBitEncoding Banks Layouts)
abbrev BlackBigonStackFanRootHandoff.Thread := blackBigonStackFanThreadBits
abbrev BlackBigonStackFanRootHandoff.Outer := blackBigonStackFanOuterStateBits
abbrev BlackBigonStackFanRootHandoff.Carry := blackBigonStackFanCarryBits
abbrev BlackBigonStackFanRootHandoff.Maybe := optionBitEncoding Carry
abbrev BlackBigonStackFanRootHandoff.Plan := prodBitEncoding Outer Pair_blackBigonStackFanRootHandoff
abbrev Input_blackBigonStackFanRootHandoff := prodBitEncoding Plan Before
abbrev BlackBigonStackFanRootHandoff.Grafted := prodBitEncoding blackBigonMixedSuccessorBits (prodBitEncoding N_blackBigonStackFanRootHandoff Rows_blackBigonStackFanRootHandoff)
abbrev BlackBigonStackFanRootHandoff.Bound := prodBitEncoding Names_blackBigonStackFanRootHandoff (prodBitEncoding Names_blackBigonStackFanRootHandoff Paths)

/-- The input of the root handoff. -/
abbrev BlackBigonStackFanRootInput := (BlackBigonStackFanOuterState × (ℕ × ℕ)) ×
  (BoundHostState × ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
      LiveHostSlotDirectory))

/-- The output of the root handoff. -/
abbrev BlackBigonStackFanRootOutput := (BlackBigonMixedSuccessor × (ℕ × List (List ProjectedHostLocalInstruction))) ×
  (List ℕ × (List ℕ × (DecoderStripPaths × DecoderStripPaths)))

/-- The bit encoding of `BlackBigonStackFanRootOutput`, as pairs of `Grafted` and `Bound`. -/
abbrev blackBigonStackFanRootOutputBits : BitEncoding BlackBigonStackFanRootOutput := prodBitEncoding Grafted Bound

/-- Use the folded paths for the ordinary numbered successor. The
whole final live binding directory remains in the returned packet. -/
def blackBigonStackFanRootProgram : Program BlackBigonStackFanRootInput (Option BlackBigonStackFanRootOutput)
    Input_blackBigonStackFanRootHandoff (optionBitEncoding blackBigonStackFanRootOutputBits) := by
  let plan := projectFirst Plan Before
  let folded := (projectFirst Outer Pair_blackBigonStackFanRootHandoff).comp plan
  let group := (projectSecond Outer Pair_blackBigonStackFanRootHandoff).comp plan
  let read := (projectFirst Thread Path_blackBigonStackFanRootHandoff).comp folded
  let clock := (projectFirst Clock Maybe).comp read
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonStackFanRootHandoff N_blackBigonStackFanRootHandoff)).comp clock
  let roots := (projectFirst Roots_blackBigonStackFanRootHandoff N_blackBigonStackFanRootHandoff).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonStackFanRootHandoff N_blackBigonStackFanRootHandoff)).comp clock)
  let ready := (projectSecond Clock Maybe).comp read
  let carry := (optionGetD Carry (([],[]),(([],[]),[]))).comp ready
  let wordCarry := prodBitEncoding addressedWordBits Names_blackBigonStackFanRootHandoff
  let transport := prodBitEncoding Path_blackBigonStackFanRootHandoff Names_blackBigonStackFanRootHandoff
  let word := (projectFirst wordCarry transport).comp carry
  let passage := (projectSecond wordCarry transport).comp carry
  let handles := (projectFirst addressedWordBits Names_blackBigonStackFanRootHandoff).comp word
  let finalCorner := (projectSecond addressedWordBits Names_blackBigonStackFanRootHandoff).comp word
  let registry := (projectSecond Path_blackBigonStackFanRootHandoff Names_blackBigonStackFanRootHandoff).comp passage
  let paths := ((projectFirst Path_blackBigonStackFanRootHandoff Names_blackBigonStackFanRootHandoff).comp passage).fanout ((projectSecond Thread Path_blackBigonStackFanRootHandoff).comp folded)
  let before := projectSecond Plan Before
  let state := (projectFirst State_blackBigonStackFanRootHandoff (prodBitEncoding Banks Layouts)).comp before
  let host := (projectSecond State_blackBigonStackFanRootHandoff (prodBitEncoding Banks Layouts)).comp before
  let banks := (projectFirst Banks Layouts).comp host
  let layouts := (projectSecond Banks Layouts).comp host
  let graft := blackBigonProjectedSuccessorProgram.comp ((handles.fanout group).fanout
    ((step.fanout (roots.fanout state)).fanout (banks.fanout (layouts.fanout paths))))
  let out := blackBigonStackFanRootOutputBits
  exact (selectByBool (optionBitEncoding out)).comp (((optionIsSome Carry).comp ready).fanout
    (((optionSome out).comp (graft.fanout (finalCorner.fanout (registry.fanout paths)))).fanout
      (constant Input_blackBigonStackFanRootHandoff (optionBitEncoding out) none)))

attribute [local irreducible] blackBigonProjectedSuccessorProgram

end SymPlGH.Record
