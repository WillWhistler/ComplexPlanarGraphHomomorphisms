module

public import SymPlGH.Problem.OpenFoldedRootSector
public import SymPlGH.Problem.Folded.FoldedWhiteRootReplay

/-!
# Splice the surviving root after an open folded petal

The transferred decoder occurrences leave the live hub. Their
original addresses remain available to the saved host. The new
decoder is grafted in the printed retired entry socket.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_openFoldedRootSplice := natBitEncoding
abbrev B_openFoldedRootSplice := boolBitEncoding
abbrev OpenFoldedRootSplice.Slot := physicalRootPortBits
open OpenFoldedRootSplice
abbrev Word_openFoldedRootSplice := listBitEncoding Slot
abbrev OpenFoldedRootSplice.Roots := rootRosterBits
abbrev OpenFoldedRootSplice.Step := fieldedCheckerboardStepBits
abbrev OpenFoldedRootSplice.Old := prodBitEncoding Step Roots

def removeFoldedHubFringesProgram : Program (List DecoratedRootSlot × RootRoster)
    RootRoster (prodBitEncoding Word_openFoldedRootSplice Roots) Roots := by
  let rowInput := prodBitEncoding Word_openFoldedRootSplice Word_openFoldedRootSplice
  let input := prodBitEncoding rowInput Slot
  let slot := projectSecond rowInput Slot
  let removed := (projectFirst Word_openFoldedRootSplice Word_openFoldedRootSplice).comp (projectFirst rowInput Slot)
  let found := (rootWordHasPortProgram Slot).comp (slot.fanout removed)
  let fringe := (projectFirst B_openFoldedRootSplice N_openFoldedRootSplice).comp slot
  let keep := (ofFiniteDomain (prodBitEncoding B_openFoldedRootSplice B_openFoldedRootSplice) B_openFoldedRootSplice (fun p => !(p.1 && p.2))).comp (fringe.fanout found)
  exact retainedWordRow (retainedFramedFilter rowInput Slot (projectSecond Word_openFoldedRootSplice Word_openFoldedRootSplice) (keep : Program _ _ input B_openFoldedRootSplice))

/-- Transfer the inward decoder occurrences out of the hub roster
while keeping the original core flags for the second stem. -/
def foldedWhiteCroppedRootRosterProgram : Program (FieldedCheckerboardStep × RootRoster) RootRoster Old Roots :=
  removeFoldedHubFringesProgram.comp
    (((projectFirst Word_openFoldedRootSplice Word_openFoldedRootSplice).comp foldedWhiteRootSectorProgram).fanout (projectSecond Step Roots))

attribute [local irreducible] foldedWhiteRootSectorProgram

/-- Graft the folded decoder after the inward transfer and retire
the original petal flags. -/
def openFoldedWhiteRootRosterProgram : Program ((FieldedCheckerboardStep × RootRoster) × ℕ) RootRoster
    (prodBitEncoding Old N_openFoldedRootSplice) Roots := by
  let source := projectFirst Old N_openFoldedRootSplice
  let step := (projectFirst Step Roots).comp source
  let cropped := foldedWhiteCroppedRootRosterProgram.comp source
  exact foldedWhiteStepRootRosterProgram.comp (step.fanout ((projectSecond Old N_openFoldedRootSplice).fanout cropped))

attribute [local irreducible] foldedWhiteStepRootRosterProgram foldedWhiteCroppedRootRosterProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev OpenFoldedRootSplice.GraphInput := FieldedEvenEdgefulInput R
abbrev OpenFoldedRootSplice.source (x : GraphInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : GraphInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
