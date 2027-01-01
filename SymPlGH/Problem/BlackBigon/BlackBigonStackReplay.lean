module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackTape
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedReplay
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Group the actual black arcs after clearing both carried controls

The second path is read on the first emitted host and registry.
The resulting original labels select the compiler for
the two bare factors and their physical decoder groups.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonStackReplay := natBitEncoding
abbrev Names_blackBigonStackReplay := listBitEncoding N_blackBigonStackReplay
abbrev BlackBigonStackReplay.Token := projectedHostTokenBits
open BlackBigonStackReplay
abbrev BlackBigonStackReplay.Tape := listBitEncoding Token
abbrev Mark_blackBigonStackReplay := liveHostProjectorMarkBits
abbrev BlackBigonStackReplay.Step := fieldedCheckerboardStepBits
abbrev Words_blackBigonStackReplay := prodBitEncoding groupedWordStateBits (prodBitEncoding Names_blackBigonStackReplay Names_blackBigonStackReplay)
abbrev BlackBigonStackReplay.Host := prodBitEncoding Step Tape
abbrev Input_blackBigonStackReplay := blackBigonProjectedReplayInputBits
abbrev BlackBigonStackReplay.Stack := blackBigonStackTapeOutputBits
abbrev BlackBigonStackReplay.Visits := listBitEncoding (prodBitEncoding N_blackBigonStackReplay N_blackBigonStackReplay)
abbrev Seams := prodBitEncoding Names_blackBigonStackReplay (prodBitEncoding Visits Visits)
abbrev Raw_blackBigonStackReplay := listBitEncoding archivedHostTokenBits
abbrev BlackBigonStackReplay.Arcs := prodBitEncoding Raw_blackBigonStackReplay Raw_blackBigonStackReplay

/-- The output of the stack replay. -/
abbrev BlackBigonStackReplayOutput := BlackBigonProjectedReplayOutput × (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)))

/-- The bit encoding of `BlackBigonStackReplayOutput`, as pairs of
    `blackBigonProjectedReplayOutputBits` and `Seams`. -/
abbrev blackBigonStackReplayOutputBits : BitEncoding BlackBigonStackReplayOutput :=
    prodBitEncoding blackBigonProjectedReplayOutputBits Seams

/-- A retained arc: host tokens and addresses. -/
abbrev BlackBigonStackRetainedArc := List ArchivedHostToken × List ℕ

/-- The bit encoding of `BlackBigonStackRetainedArc`, as pairs of `Raw` and `Names`. -/
abbrev blackBigonStackRetainedArcBits : BitEncoding BlackBigonStackRetainedArc := prodBitEncoding Raw_blackBigonStackReplay Names_blackBigonStackReplay

/-- The stack replay output with a retained arc. -/
abbrev BlackBigonStackRetainedOutput := BlackBigonStackReplayOutput × BlackBigonStackRetainedArc

/-- The bit encoding of `BlackBigonStackRetainedOutput`, as pairs of
    `blackBigonStackReplayOutputBits` and `blackBigonStackRetainedArcBits`. -/
abbrev blackBigonStackRetainedOutputBits : BitEncoding BlackBigonStackRetainedOutput :=
  prodBitEncoding blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits

/-- The retained output with the fringe sort state. -/
abbrev BlackBigonStackSortedOutput := BlackBigonStackRetainedOutput × FringeSortState

/-- The bit encoding of `BlackBigonStackSortedOutput`, as pairs of
    `blackBigonStackRetainedOutputBits` and `fringeSortStateBits`. -/
abbrev blackBigonStackSortedOutputBits : BitEncoding BlackBigonStackSortedOutput :=
  prodBitEncoding blackBigonStackRetainedOutputBits fringeSortStateBits

/-- The actual shared replay returns its two paid group addresses,
both sets of strip aliases and the front arc with its pre-sort
bindings. The printed sort uses those bindings and exposes each group. -/
def blackBigonStackSortedProgram : Program BlackBigonProjectedReplayInput
    (Option BlackBigonStackSortedOutput) Input_blackBigonStackReplay (optionBitEncoding blackBigonStackSortedOutputBits) := by
  let entrance := projectFirst Words_blackBigonStackReplay Host
  let words := (projectFirst groupedWordStateBits (prodBitEncoding Names_blackBigonStackReplay Names_blackBigonStackReplay)).comp entrance
  let names := (projectSecond groupedWordStateBits (prodBitEncoding Names_blackBigonStackReplay Names_blackBigonStackReplay)).comp entrance
  let old := (projectSecond Names_blackBigonStackReplay Names_blackBigonStackReplay).comp names
  let roots := (projectFirst Names_blackBigonStackReplay Names_blackBigonStackReplay).comp names
  let host := projectSecond Words_blackBigonStackReplay Host
  let step := (projectFirst Step Tape).comp host
  let tape := (projectSecond Step Tape).comp host
  let marks := blackBigonProjectedMarksProgram.comp step
  let first := (projectFirst Mark_blackBigonStackReplay Mark_blackBigonStackReplay).comp marks
  let second := (projectSecond Mark_blackBigonStackReplay Mark_blackBigonStackReplay).comp marks
  let one := blackBigonStackTapeProgram.comp ((first.fanout tape).fanout old)
  let firstRead := (optionGetD Stack ([],[],[])).comp one
  let middle := (projectFirst Tape Visits).comp ((projectSecond Names_blackBigonStackReplay (prodBitEncoding Tape Visits)).comp firstRead)
  let firstRegistry := (projectFirst Names_blackBigonStackReplay (prodBitEncoding Tape Visits)).comp firstRead
  let two := blackBigonStackTapeProgram.comp ((second.fanout middle).fanout firstRegistry)
  let finalRead := (optionGetD Stack ([],[],[])).comp two
  let final := (projectFirst Tape Visits).comp ((projectSecond Names_blackBigonStackReplay (prodBitEncoding Tape Visits)).comp finalRead)
  let registry := (projectFirst Names_blackBigonStackReplay (prodBitEncoding Tape Visits)).comp finalRead
  let arcs := blackBigonProjectedArcsProgram.comp (step.fanout final)
  let based := blackBigonLeftBasedHostProgram.comp (step.fanout ((optionGetD Arcs ([],[])).comp arcs))
  let grouped := archivedHostGroupedWithSortProgram.comp ((words.fanout (roots.fanout registry)).fanout based)
  let front := (projectFirst Raw_blackBigonStackReplay Raw_blackBigonStackReplay).comp based
  let leftVisits := (projectSecond Tape Visits).comp ((projectSecond Names_blackBigonStackReplay (prodBitEncoding Tape Visits)).comp
      firstRead)
  let rightVisits := (projectSecond Tape Visits).comp ((projectSecond Names_blackBigonStackReplay (prodBitEncoding Tape Visits)).comp
      finalRead)
  let Sorted := sortedFringeGroupedStateBits
  let Stage := prodBitEncoding archivedHostGroupedReceiptBits fringeSortStateBits
  let Cuts := prodBitEncoding Raw_blackBigonStackReplay Seams
  let prepared := grouped.fanout (front.fanout (registry.fanout (leftVisits.fanout rightVisits)))
  let paid := (projectFirst archivedHostGroupedReceiptBits fringeSortStateBits).comp (projectFirst Stage Cuts)
  let sort := (projectSecond archivedHostGroupedReceiptBits fringeSortStateBits).comp (projectFirst Stage Cuts)
  let retained := projectSecond Stage Cuts
  let firstArc := (projectFirst Raw_blackBigonStackReplay Seams).comp retained
  let sweep := cornerSweepTapeProgram.comp ((constant (prodBitEncoding Stage Cuts) boolBitEncoding true).fanout
      firstArc)
  let group := ((projectFirst Sorted Names_blackBigonStackReplay).comp paid).fanout sweep
  let oldResult := group.fanout ((projectSecond Raw_blackBigonStackReplay Seams).comp retained)
  let joined := oldResult.fanout (firstArc.fanout ((projectSecond Sorted Names_blackBigonStackReplay).comp paid))
  let result := (joined.fanout sort).comp prepared
  let bit := boolBitEncoding
  let and := ofFiniteDomain (prodBitEncoding bit bit) bit (fun p => p.1 && p.2)
  let all := and.comp (((optionIsSome Stack).comp one).fanout
    (and.comp (((optionIsSome Stack).comp two).fanout ((optionIsSome Arcs).comp arcs))))
  let out := optionBitEncoding blackBigonStackSortedOutputBits
  exact (selectByBool out).comp
    (all.fanout (((optionSome blackBigonStackSortedOutputBits).comp result).fanout (constant Input_blackBigonStackReplay out none)))

/-- Keep the grouped cuts and their occupied arc receipt in the
original output format. -/
def blackBigonStackReplayRetainedProgram : Program BlackBigonProjectedReplayInput
    (Option BlackBigonStackRetainedOutput) Input_blackBigonStackReplay (optionBitEncoding blackBigonStackRetainedOutputBits) :=
  (mapOptionProgram (projectFirst blackBigonStackRetainedOutputBits fringeSortStateBits)
    (((.empty,[],[],[]),([],[])),(([],[]),[]))).comp blackBigonStackSortedProgram

/-- Read the grouped roots and strip aliases from the shared replay. -/
def blackBigonStackReplayProgram : Program BlackBigonProjectedReplayInput (Option BlackBigonStackReplayOutput)
    Input_blackBigonStackReplay (optionBitEncoding blackBigonStackReplayOutputBits) :=
  (mapOptionProgram (projectFirst blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits)
    ((.empty,[],[],[]),([],[]))).comp blackBigonStackReplayRetainedProgram

attribute [local irreducible] blackBigonStackTapeProgram leftBasedBlackBigonProjectedReplayProgram
  blackBigonProjectedMarksProgram blackBigonProjectedArcsProgram

attribute [local irreducible] blackBigonStackReplayRetainedProgram blackBigonStackReplayProgram

end SymPlGH.Record
