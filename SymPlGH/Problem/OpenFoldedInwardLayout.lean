module

public import SymPlGH.Problem.Cyclic.CyclicOpenedLeafSlots
public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripReplay
public import SymPlGH.Problem.OpenFoldedRootSector
public import SymPlGH.Problem.PhysicalCopiedRootLayout

/-!
# Read the transferred inward fringes on their original paths

Use the decoded fringe names between the two hub controls.
The port read uses the updated decoder paths of the entry fan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_openFoldedInwardLayout := natBitEncoding
abbrev B_openFoldedInwardLayout := boolBitEncoding
abbrev OpenFoldedInwardLayout.Slot := physicalRootPortBits
open OpenFoldedInwardLayout
abbrev Row_openFoldedInwardLayout := listBitEncoding Slot
abbrev OpenFoldedInwardLayout.Step := fieldedCheckerboardStepBits
abbrev OpenFoldedInwardLayout.Selection := prodBitEncoding Step rootRosterBits
abbrev OpenFoldedInwardLayout.Sites := prodBitEncoding Selection N_openFoldedInwardLayout
abbrev OpenFoldedInwardLayout.Ports := prodBitEncoding rootFringeDirectoryBits decoderStripPathsBits
abbrev Input_openFoldedInwardLayout := prodBitEncoding Sites Ports
abbrev OpenFoldedInwardLayout.Names := listBitEncoding N_openFoldedInwardLayout

/-- Put the original inward decoder ports in a COPY factor,
reading each old paid address and its updated strip list. -/
def foldedWhiteInwardLayoutProgram : Program (((FieldedCheckerboardStep × RootRoster) × ℕ) ×
    (RootFringeDirectory × DecoderStripPaths)) ArchivedHostLocalSlot Input_openFoldedInwardLayout archivedHostLocalSlotBits := by
  let cut := projectFirst Sites Ports
  let main := (projectFirst Selection N_openFoldedInwardLayout).comp cut
  let slots := foldedWhiteStepSlotsProgram.comp ((projectFirst Step rootRosterBits).comp main)
  let entry := (projectFirst N_openFoldedInwardLayout (prodBitEncoding N_openFoldedInwardLayout (prodBitEncoding N_openFoldedInwardLayout B_openFoldedInwardLayout))).comp slots
  let mark := (constant Input_openFoldedInwardLayout B_openFoldedInwardLayout false).fanout entry
  let inward := (projectFirst Row_openFoldedInwardLayout Row_openFoldedInwardLayout).comp (foldedWhiteRootSectorProgram.comp main)
  let comesFrom := (consFramedList Slot).comp (mark.fanout inward)
  let site := checkerboardBlackSocketPairProgram.comp (((projectSecond Selection N_openFoldedInwardLayout).comp cut).fanout entry)
  exact copiedRootLayoutProgram.comp ((projectSecond Sites Ports).fanout
    ((comesFrom.fanout site).fanout (constant Input_openFoldedInwardLayout Names [])))

attribute [local irreducible] foldedWhiteStepSlotsProgram foldedWhiteRootSectorProgram copiedRootLayoutProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev GraphInput := FieldedEvenEdgefulInput R
private abbrev source (x : GraphInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : GraphInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
