module

public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf
public import SymPlGH.Problem.Terminal.TerminalWhiteHostComponents

/-!
# Split the open folded petal at its original host corners

Read the old positive face order from the retained exit. The
outside precedes the removed entry and the interior follows it,
including the tip. Both intervals keep their original addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_foldedWhiteHostInterval := natBitEncoding
abbrev B_foldedWhiteHostInterval := boolBitEncoding
abbrev Socket_foldedWhiteHostInterval := checkerboardSocketPairBits
abbrev FoldedWhiteHostInterval.Slot := sumBitEncoding Socket_foldedWhiteHostInterval N_foldedWhiteHostInterval
open FoldedWhiteHostInterval
abbrev Word_foldedWhiteHostInterval := listBitEncoding Slot
abbrev Words_foldedWhiteHostInterval := listBitEncoding Word_foldedWhiteHostInterval
abbrev FoldedWhiteHostInterval.Step := fieldedCheckerboardStepBits
abbrev FoldedWhiteHostInterval.Clock := prodBitEncoding Step N_foldedWhiteHostInterval
abbrev Marks_foldedWhiteHostInterval := prodBitEncoding Slot Slot
abbrev FoldedWhiteHostInterval.Reply := prodBitEncoding Word_foldedWhiteHostInterval Word_foldedWhiteHostInterval

def foldedHostSplit :
    Program ((DegreeTwoHostSlot × DegreeTwoHostSlot) × List DegreeTwoHostSlot)
      (List DegreeTwoHostSlot × List DegreeTwoHostSlot) (prodBitEncoding Marks_foldedWhiteHostInterval Word_foldedWhiteHostInterval) Reply := by
  let input := prodBitEncoding Marks_foldedWhiteHostInterval Word_foldedWhiteHostInterval
  let slots := projectFirst Marks_foldedWhiteHostInterval Word_foldedWhiteHostInterval
  let exit := (projectFirst Slot Slot).comp slots
  let entry := (projectSecond Slot Slot).comp slots
  let raw := projectSecond Marks_foldedWhiteHostInterval Word_foldedWhiteHostInterval
  let follow := (degreeTwoPhysicalVisitsProgram Slot).comp (raw.fanout exit)
  let rank := (firstIndexFramedList Slot).comp (entry.fanout follow)
  let tail := add.comp (rank.fanout (constant input N_foldedWhiteHostInterval 1))
  exact ((dropVariableFramedList Slot).comp (tail.fanout follow)).fanout
    ((takeFramedList Slot).comp (rank.fanout follow))

def foldedHostMarks : Program (FieldedCheckerboardStep × ℕ)
    (DegreeTwoHostSlot × DegreeTwoHostSlot) Clock Marks_foldedWhiteHostInterval := by
  let step := projectFirst Step N_foldedWhiteHostInterval
  let negative := projectSecond Step N_foldedWhiteHostInterval
  let printed := foldedWhiteStepSlotsProgram.comp step
  let first := (projectFirst N_foldedWhiteHostInterval (prodBitEncoding N_foldedWhiteHostInterval (prodBitEncoding N_foldedWhiteHostInterval B_foldedWhiteHostInterval))).comp printed
  let tail := (projectSecond N_foldedWhiteHostInterval (prodBitEncoding N_foldedWhiteHostInterval (prodBitEncoding N_foldedWhiteHostInterval B_foldedWhiteHostInterval))).comp printed
  let last := (projectFirst N_foldedWhiteHostInterval B_foldedWhiteHostInterval).comp ((projectSecond N_foldedWhiteHostInterval (prodBitEncoding N_foldedWhiteHostInterval B_foldedWhiteHostInterval)).comp tail)
  let place (port : Program (FieldedCheckerboardStep × ℕ) ℕ Clock N_foldedWhiteHostInterval) :=
    (sumInl Socket_foldedWhiteHostInterval N_foldedWhiteHostInterval).comp (checkerboardBlackSocketPairProgram.comp (negative.fanout port))
  exact (place last).fanout (place first)

attribute [local irreducible] foldedWhiteStepSlotsProgram

/-- The selected opening and complementary outside word both
come from the original numbered black host row. -/
def foldedWhiteStepHostIntervalProgram :
    Program ((FieldedCheckerboardStep × ℕ) × List (List DegreeTwoHostSlot))
      (List DegreeTwoHostSlot × List DegreeTwoHostSlot) (prodBitEncoding Clock Words_foldedWhiteHostInterval) Reply := by
  let cuts := foldedHostMarks.comp (projectFirst Clock Words_foldedWhiteHostInterval)
  let outside := projectSecond Clock Words_foldedWhiteHostInterval
  let exit := (projectFirst Slot Slot).comp cuts
  let old := (rootWordContainingPortProgram Slot).comp (exit.fanout outside)
  exact foldedHostSplit.comp (cuts.fanout old)

attribute [local irreducible] foldedHostMarks foldedWhiteStepHostIntervalProgram

end SymPlGH.Record
