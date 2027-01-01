module

public import SymPlGH.Problem.Degree.DegreeTwoAddressedCyclicWrite
public import SymPlGH.Problem.Degree.DegreeTwoCyclicArchiveRebind
public import SymPlGH.Problem.Degree.DegreeTwoSavedWordReplay
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Replay the saved word and physical references of a cyclic M2

The selected exterior determines both the live write and the retained
passages. The saved owner printed by the write supplies the word and
decoder-strip replay, whose middle word is stored at the new passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.NativeOwner

abbrev N_degreeTwoCyclicPaidReplay := natBitEncoding
abbrev B_degreeTwoCyclicPaidReplay := boolBitEncoding
private abbrev Hints := listBitEncoding unitBitEncoding
abbrev DegreeTwoCyclicPaidReplay.Step := fieldedCheckerboardStepBits
open DegreeTwoCyclicPaidReplay
abbrev DegreeTwoCyclicPaidReplay.Token := projectedHostTokenBits
abbrev DegreeTwoCyclicPaidReplay.Local := projectedHostLocalInstructionBits
abbrev Row_degreeTwoCyclicPaidReplay := listBitEncoding Local
abbrev Rows_degreeTwoCyclicPaidReplay := listBitEncoding Row_degreeTwoCyclicPaidReplay
abbrev DegreeTwoCyclicPaidReplay.Numbers := listBitEncoding N_degreeTwoCyclicPaidReplay
abbrev DegreeTwoCyclicPaidReplay.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
private abbrev Clock := prodBitEncoding Step (prodBitEncoding Rows_degreeTwoCyclicPaidReplay Rows_degreeTwoCyclicPaidReplay)
private abbrev Save := prodBitEncoding Clock (prodBitEncoding Raw archivedHostLocalSlotBits)
private abbrev Writer := prodBitEncoding Save Hints
abbrev DegreeTwoCyclicPaidReplay.Archives := prodBitEncoding N_degreeTwoCyclicPaidReplay (prodBitEncoding Raw Rows_degreeTwoCyclicPaidReplay)
abbrev DegreeTwoCyclicPaidReplay.Written := prodBitEncoding Archives Rows_degreeTwoCyclicPaidReplay
abbrev State_degreeTwoCyclicPaidReplay := boundHostStateBits
abbrev DegreeTwoCyclicPaidReplay.Words := prodBitEncoding addressedWordBits savedHostWordRosterBits
abbrev Roots_degreeTwoCyclicPaidReplay := rootRosterBits
abbrev DegreeTwoCyclicPaidReplay.Paths := decoderStripPathsBits
abbrev DegreeTwoCyclicPaidReplay.WordInput := prodBitEncoding Words (prodBitEncoding Roots_degreeTwoCyclicPaidReplay Paths)
abbrev DegreeTwoCyclicPaidReplay.Before := prodBitEncoding State_degreeTwoCyclicPaidReplay WordInput
abbrev StepExterior := prodBitEncoding Step (prodBitEncoding N_degreeTwoCyclicPaidReplay Row_degreeTwoCyclicPaidReplay)
abbrev ReplayContext := prodBitEncoding Written (prodBitEncoding StepExterior Before)
abbrev DegreeTwoCyclicPaidReplay.Wire := prodBitEncoding (prodBitEncoding addressedWordBits N_degreeTwoCyclicPaidReplay) (prodBitEncoding Paths Numbers)
abbrev DegreeTwoCyclicPaidReplay.Replay := prodBitEncoding State_degreeTwoCyclicPaidReplay Wire

/-- The data of the cyclic replay. -/
abbrev DegreeTwoCyclicReplayData :=
  BoundHostState × ((AddressedWord × SavedHostWordRoster) × (RootRoster × DecoderStripPaths))

/-- The output of the cyclic replay. -/
abbrev DegreeTwoCyclicReplayOutput :=
  BoundHostState × ((AddressedWord × ℕ) × (DecoderStripPaths × List ℕ))

/-- The input of the addressed cyclic replay. -/
abbrev DegreeTwoAddressedCyclicReplayInput := (DegreeTwoSelectedBareSaveInput × List Unit) × DegreeTwoCyclicReplayData

def projectedReferencesProgram : Program (List ProjectedHostLocalInstruction) (List ℕ) Row_degreeTwoCyclicPaidReplay Numbers :=
  (flattenFramedList N_degreeTwoCyclicPaidReplay).comp
    (mapFramedList (twoWaySumProgram (constant Token Numbers []) (singletonFramedList N_degreeTwoCyclicPaidReplay)))

/-- Use the owner allocated by the saved write both for the
addressed word compiler and for the new passage binding. -/
def degreeTwoCyclicSavedAndBoundProgram :
    Program (DegreeTwoProjectedWriteResult ×
      ((FieldedCheckerboardStep × ℕ × List ProjectedHostLocalInstruction) × DegreeTwoCyclicReplayData))
      DegreeTwoCyclicReplayOutput ReplayContext Replay := by
  let retained := projectSecond Written (prodBitEncoding StepExterior Before)
  let archive := (projectFirst Archives Rows_degreeTwoCyclicPaidReplay).comp (projectFirst Written (prodBitEncoding StepExterior Before))
  let owner := (projectFirst N_degreeTwoCyclicPaidReplay (prodBitEncoding Raw Rows_degreeTwoCyclicPaidReplay)).comp archive
  let raw := (projectFirst Raw Rows_degreeTwoCyclicPaidReplay).comp ((projectSecond N_degreeTwoCyclicPaidReplay (prodBitEncoding Raw Rows_degreeTwoCyclicPaidReplay)).comp archive)
  let cut := (projectFirst StepExterior Before).comp retained
  let step := (projectFirst Step (prodBitEncoding N_degreeTwoCyclicPaidReplay Row_degreeTwoCyclicPaidReplay)).comp cut
  let positionAndExterior := (projectSecond Step (prodBitEncoding N_degreeTwoCyclicPaidReplay Row_degreeTwoCyclicPaidReplay)).comp cut
  let before := (projectSecond StepExterior Before).comp retained
  let data := (projectSecond State_degreeTwoCyclicPaidReplay WordInput).comp before
  let words := (projectFirst Words (prodBitEncoding Roots_degreeTwoCyclicPaidReplay Paths)).comp data
  let oldPaths := (projectSecond Words (prodBitEncoding Roots_degreeTwoCyclicPaidReplay Paths)).comp data
  let roots := (projectFirst Roots_degreeTwoCyclicPaidReplay Paths).comp oldPaths
  let paths := (projectSecond Roots_degreeTwoCyclicPaidReplay Paths).comp oldPaths
  let wire := degreeTwoSavedWordReplayProgram.comp ((raw.fanout owner).fanout words |>.fanout
    ((step.fanout roots).fanout paths))
  let enlarged := prodBitEncoding ReplayContext Wire
  let source := projectFirst ReplayContext Wire
  let emitted := projectSecond ReplayContext Wire
  let word := (projectSecond addressedWordBits N_degreeTwoCyclicPaidReplay).comp
    ((projectFirst (prodBitEncoding addressedWordBits N_degreeTwoCyclicPaidReplay) (prodBitEncoding Paths Numbers)).comp emitted)
  let flags := (degreeTwoStepAnchorProgram.comp step).fanout (degreeTwoStepFollowingHostProgram.comp step)
  let binding := (((owner.comp source).fanout word).fanout
    ((constant enlarged B_degreeTwoCyclicPaidReplay false).fanout (flags.comp source)))
  let index := (projectFirst N_degreeTwoCyclicPaidReplay Row_degreeTwoCyclicPaidReplay).comp positionAndExterior
  let refs := (projectedReferencesProgram.comp (projectSecond N_degreeTwoCyclicPaidReplay Row_degreeTwoCyclicPaidReplay)).comp positionAndExterior
  let install := degreeTwoCyclicArchiveRebindProgram.comp
    ((((projectFirst State_degreeTwoCyclicPaidReplay WordInput).comp before).comp source).fanout
      ((index.comp source).fanout (binding.fanout (refs.comp source))))
  exact (install.fanout emitted).comp ((Program.identity ReplayContext).fanout wire)

private abbrev Input := prodBitEncoding Writer Before
private abbrev Selection := prodBitEncoding N_degreeTwoCyclicPaidReplay (optionBitEncoding Row_degreeTwoCyclicPaidReplay)
private abbrev Output := optionBitEncoding (prodBitEncoding Written Replay)

attribute [local irreducible] degreeTwoCyclicBareWriteProgram degreeTwoSelectedAddressedExteriorProgram
  degreeTwoCyclicSavedAndBoundProgram

end SymPlGH.Record
