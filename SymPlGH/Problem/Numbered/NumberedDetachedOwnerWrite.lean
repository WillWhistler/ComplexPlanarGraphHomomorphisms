module

public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedRecord
public import SymPlGH.Problem.Numbered.NumberedOwnerRecipeInstall
public import SymPlGH.Problem.Measured.MeasuredOwnerRecipeCharge
public import SymPlGH.Problem.Live.LiveFoldedReplayLoad

/-!
# Install the paid black-leaf completion on the numbered replay state
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2400

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_numberedDetachedOwnerWrite := natBitEncoding
abbrev Sites_numberedDetachedOwnerWrite := listBitEncoding N_numberedDetachedOwnerWrite
abbrev Root_numberedDetachedOwnerWrite := blackLeafDetachedRecordRootBits
abbrev NumberedDetachedOwnerWrite.Store := foldedOwnerRecipeStoreBits
open NumberedDetachedOwnerWrite
abbrev NumberedDetachedOwnerWrite.Cups := foldedOwnerCupCatalogueBits
abbrev NumberedDetachedOwnerWrite.Numbered := numberedFoldedReplayOwnersBits
abbrev NumberedDetachedOwnerWrite.Live := liveFoldedReplayOwnersBits
abbrev NumberedDetachedOwnerWrite.Args := prodBitEncoding Sites_numberedDetachedOwnerWrite Root_numberedDetachedOwnerWrite
abbrev NumberedDetachedOwnerWrite.In := prodBitEncoding Numbered Args

attribute [local irreducible] installNumberedOwnerRecipeProgram appendDetachedOwnerRecipeProgram

/-- The program that installs a detached black-leaf completion on the numbered replay owners, or
    reports failure. -/
def numberedDetachedOwnerWriteProgram : Program
    (NumberedFoldedReplayOwners × (List ℕ × BlackLeafDetachedRecordRoot)) (Option NumberedFoldedReplayOwners)
    In (optionBitEncoding Numbered) := by
  let old := projectFirst Numbered Args
  let input := projectSecond Numbered Args
  let live := (projectFirst Live Sites_numberedDetachedOwnerWrite).comp old
  let store := (projectFirst Store (listBitEncoding foldedOwnerVacuumRowBits)).comp
    ((projectFirst liveFoldedOwnersBits liveFoldedCoefficientIndexBits).comp live)
  let cups := (projectSecond (listBitEncoding (optionBitEncoding N_numberedDetachedOwnerWrite)) Cups).comp
    ((projectSecond liveFoldedOwnersBits liveFoldedCoefficientIndexBits).comp live)
  let retired := (projectFirst Sites_numberedDetachedOwnerWrite Root_numberedDetachedOwnerWrite).comp input
  let root := (projectSecond Sites_numberedDetachedOwnerWrite Root_numberedDetachedOwnerWrite).comp input
  let saved := appendDetachedOwnerRecipeProgram.comp (root.fanout store)
  exact installNumberedOwnerRecipeProgram.comp (old.fanout (retired.fanout (saved.fanout cups)))

end SymPlGH.Record
