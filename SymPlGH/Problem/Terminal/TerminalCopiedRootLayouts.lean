module

public import SymPlGH.Problem.CopiedRootLayout
public import SymPlGH.Problem.Terminal.TerminalMixedHostGrouping

/-!
# Install the two original COPY layouts at the terminal host

The last cut supplies its original base and tip. Their marked
root contours give the ordered decoder ports and the two new
layout entries. Other slots retain their existing reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_terminalCopiedRootLayouts := natBitEncoding
abbrev B_terminalCopiedRootLayouts := boolBitEncoding
abbrev Names_terminalCopiedRootLayouts := listBitEncoding N_terminalCopiedRootLayouts
abbrev TerminalCopiedRootLayouts.Outer := prodBitEncoding Names_terminalCopiedRootLayouts Names_terminalCopiedRootLayouts
open TerminalCopiedRootLayouts
abbrev TerminalCopiedRootLayouts.Strips := prodBitEncoding Names_terminalCopiedRootLayouts (listBitEncoding Names_terminalCopiedRootLayouts)
abbrev TerminalCopiedRootLayouts.Layout := archivedHostLocalSlotBits
abbrev TerminalCopiedRootLayouts.Directory := liveHostSlotDirectoryBits
abbrev TerminalCopiedRootLayouts.Slot := boundHostSlotBits
abbrev Root_terminalCopiedRootLayouts := listBitEncoding physicalRootPortBits
abbrev Roots_terminalCopiedRootLayouts := rootRosterBits
abbrev TerminalCopiedRootLayouts.Host := boundHostStateBits
abbrev TerminalCopiedRootLayouts.Step := fieldedCheckerboardStepBits
abbrev TerminalCopiedRootLayouts.Clock := prodBitEncoding Step N_terminalCopiedRootLayouts
private abbrev Socket := checkerboardSocketPairBits
abbrev TerminalCopiedRootLayouts.Word := boundHostWordBits
abbrev TerminalCopiedRootLayouts.Command := selectedHostRecipeInputBits
abbrev Data_terminalCopiedRootLayouts := prodBitEncoding Directory (prodBitEncoding Strips Outer)
abbrev Input_terminalCopiedRootLayouts := prodBitEncoding Command Data_terminalCopiedRootLayouts

/-- The program that installs the two original copy layouts at the terminal host in the live slot
    directory. -/
def terminalCopiedRootLayoutsProgram : Program
    (SelectedHostRecipeInput × (LiveHostSlotDirectory × ((List ℕ × List (List ℕ)) × (List ℕ × List ℕ))))
    LiveHostSlotDirectory Input_terminalCopiedRootLayouts Directory := by
  let command := projectFirst Command Data_terminalCopiedRootLayouts
  let data := projectSecond Command Data_terminalCopiedRootLayouts
  let prior := (projectFirst Directory (prodBitEncoding Strips Outer)).comp data
  let geometry := (projectSecond Directory (prodBitEncoding Strips Outer)).comp data
  let strips := (projectFirst Strips Outer).comp geometry
  let outer := (projectSecond Strips Outer).comp geometry
  let read := terminalWhiteBoundHostComponentsProgram.comp command
  let roots := (projectFirst (prodBitEncoding Root_terminalCopiedRootLayouts Root_terminalCopiedRootLayouts) Word).comp read
  let clock := (projectFirst Clock (prodBitEncoding Roots_terminalCopiedRootLayouts Host)).comp command
  let step := (projectFirst Step N_terminalCopiedRootLayouts).comp clock
  let negative := (projectSecond Step N_terminalCopiedRootLayouts).comp clock
  let marks := foldedWhiteStepSlotsProgram.comp step
  let base := (projectFirst N_terminalCopiedRootLayouts (prodBitEncoding N_terminalCopiedRootLayouts (prodBitEncoding N_terminalCopiedRootLayouts B_terminalCopiedRootLayouts))).comp marks
  let tip := (projectFirst N_terminalCopiedRootLayouts (prodBitEncoding N_terminalCopiedRootLayouts B_terminalCopiedRootLayouts)).comp
    ((projectSecond N_terminalCopiedRootLayouts (prodBitEncoding N_terminalCopiedRootLayouts (prodBitEncoding N_terminalCopiedRootLayouts B_terminalCopiedRootLayouts))).comp marks)
  let baseSocket := checkerboardBlackSocketPairProgram.comp (negative.fanout base)
  let tipSocket := checkerboardBlackSocketPairProgram.comp (negative.fanout tip)
  let original := (projectSecond Roots_terminalCopiedRootLayouts Host).comp ((projectSecond Clock (prodBitEncoding Roots_terminalCopiedRootLayouts Host)).comp command)
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp original
  let binders := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let context := binders.fanout strips
  let based := copiedRootLayoutProgram.comp
    (context.fanout ((((projectFirst Root_terminalCopiedRootLayouts Root_terminalCopiedRootLayouts).comp roots).fanout baseSocket).fanout
      ((projectFirst Names_terminalCopiedRootLayouts Names_terminalCopiedRootLayouts).comp outer)))
  let tipped := copiedRootLayoutProgram.comp
    (context.fanout ((((projectSecond Root_terminalCopiedRootLayouts Root_terminalCopiedRootLayouts).comp roots).fanout tipSocket).fanout
      ((projectSecond Names_terminalCopiedRootLayouts Names_terminalCopiedRootLayouts).comp outer)))
  let mark := sumInl checkerboardSocketPairBits (sumBitEncoding N_terminalCopiedRootLayouts N_terminalCopiedRootLayouts)
  let keys := (consFramedList Slot).comp ((mark.comp baseSocket).fanout ((consFramedList Slot).comp
    ((mark.comp tipSocket).fanout ((projectFirst Word (listBitEncoding Layout)).comp prior))))
  let values := listBitEncoding Layout
  let layouts := (consFramedList Layout).comp (based.fanout ((consFramedList Layout).comp
    (tipped.fanout ((projectSecond Word values).comp prior))))
  exact keys.fanout layouts

/-- The terminal layouts program prepends the base and tip corners to the prior directory, with the
    copied root layouts of their root words as their layouts. -/
theorem terminalCopiedRootLayoutsProgram_run (input : SelectedHostRecipeInput) (prior : LiveHostSlotDirectory)
    (strips : List ℕ × List (List ℕ)) (outer : List ℕ × List ℕ) :
    let read := terminalWhiteBoundHostComponentsProgram.run input
    let marks := foldedWhiteStepSlotsProgram.run input.1.1
    let base := checkerboardBlackSocketPair input.1.2 marks.1
    let tip := checkerboardBlackSocketPair input.1.2 marks.2.1
    let place root p extra := copiedRootLayoutProgram.run ((input.2.2.1.1,strips),(root,p),extra)
    terminalCopiedRootLayoutsProgram.run (input,prior,strips,outer) =
      (corner base :: corner tip :: prior.1,place read.1.1 base outer.1 :: place read.1.2 tip outer.2 :: prior.2) := by
  simp only [terminalCopiedRootLayoutsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    checkerboardBlackSocketPairProgram_run,sumInl_run,consFramedList_run]
  rfl

/-- If the two marks of the step are distinct, the terminal layouts program stores at the base and
    tip corners the copied root layouts of their root words, and leaves the layout of every other
    slot as in the prior directory. -/
theorem terminalCopiedRootLayoutsProgram_lookups (input : SelectedHostRecipeInput) (prior : LiveHostSlotDirectory)
    (strips : List ℕ × List (List ℕ)) (outer : List ℕ × List ℕ)
    (distinct : (foldedWhiteStepSlotsProgram.run input.1.1).1 ≠ (foldedWhiteStepSlotsProgram.run input.1.1).2.1) :
    let read := terminalWhiteBoundHostComponentsProgram.run input
    let marks := foldedWhiteStepSlotsProgram.run input.1.1
    let base := checkerboardBlackSocketPair input.1.2 marks.1
    let tip := checkerboardBlackSocketPair input.1.2 marks.2.1
    let place root p extra := copiedRootLayoutProgram.run ((input.2.2.1.1,strips),(root,p),extra)
    let out := terminalCopiedRootLayoutsProgram.run (input,prior,strips,outer)
    out.2[out.1.idxOf (corner base)]? = some (place read.1.1 base outer.1) ∧
      out.2[out.1.idxOf (corner tip)]? = some (place read.1.2 tip outer.2) ∧
      ∀ slot, slot ≠ corner base → slot ≠ corner tip →
        out.2[out.1.idxOf slot]? = prior.2[prior.1.idxOf slot]? := by
  intro read marks base tip place out
  have apart : corner base ≠ corner tip := fun same => distinct (congrArg Prod.fst (Sum.inl.inj same))
  have compiled := terminalCopiedRootLayoutsProgram_run input prior strips outer
  change out = (corner base :: corner tip :: prior.1, place read.1.1 base outer.1 :: place read.1.2 tip outer.2 ::
      prior.2)
    at compiled
  rw [compiled]
  refine ⟨by simp only [List.idxOf_cons_self,List.getElem?_cons_zero],?_,?_⟩
  · simp only [List.idxOf_cons_ne _ apart,List.idxOf_cons_self,List.getElem?_cons_succ,List.getElem?_cons_zero]
  · intro slot awayBase awayTip
    simp only [List.idxOf_cons_ne _ awayBase.symm,List.idxOf_cons_ne _ awayTip.symm,List.getElem?_cons_succ]

private abbrev Archive := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
private abbrev WordState := prodBitEncoding groupedWordStateBits Outer
private abbrev Grouping := prodBitEncoding WordState (prodBitEncoding Archive Input_terminalCopiedRootLayouts)

end SymPlGH.Record
