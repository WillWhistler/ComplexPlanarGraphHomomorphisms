module

public import SymPlGH.Problem.Live.LiveHostLayoutFit
public import SymPlGH.Problem.BoundHostArchiveCensus
public import SymPlGH.Problem.Initial.InitialBoundHostContours
public import SymPlGH.Problem.PhysicalCopiedRootLayout
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootReplay

/-!
# Seed the layout directory at every original black corner

The original contours and their decoder bindings come from the same
marked input. Each clock-zero corner starts with the original COPY
ports and empty routed strip lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

abbrev N_initialLiveHostLayouts := natBitEncoding
abbrev B_initialLiveHostLayouts := boolBitEncoding
private abbrev Root := listBitEncoding physicalRootPortBits
abbrev Socket_initialLiveHostLayouts := checkerboardSocketPairBits
private abbrev Slot := boundHostSlotBits
abbrev InitialLiveHostLayouts.Directory := rootFringeDirectoryBits
open InitialLiveHostLayouts
abbrev Context_initialLiveHostLayouts := prodBitEncoding rootRosterBits Directory
abbrev InitialLiveHostLayouts.Strips := prodBitEncoding (listBitEncoding N_initialLiveHostLayouts) (listBitEncoding (listBitEncoding N_initialLiveHostLayouts))
abbrev Output_initialLiveHostLayouts := archivedHostLocalSlotBits

def originalCornerLayoutProgram :
    Program ((RootRoster × RootFringeDirectory) × CheckerboardSocketPair) ArchivedHostLocalSlot
      (prodBitEncoding Context_initialLiveHostLayouts Socket_initialLiveHostLayouts) Output_initialLiveHostLayouts := by
  let input := prodBitEncoding Context_initialLiveHostLayouts Socket_initialLiveHostLayouts
  let current := projectFirst Context_initialLiveHostLayouts Socket_initialLiveHostLayouts
  let site := projectSecond Context_initialLiveHostLayouts Socket_initialLiveHostLayouts
  let roots := (projectFirst rootRosterBits Directory).comp current
  let bindings := (projectSecond rootRosterBits Directory).comp current
  let dart := (projectFirst N_initialLiveHostLayouts (prodBitEncoding physicalRootPortBits physicalRootPortBits)).comp site
  let mark := (constant input B_initialLiveHostLayouts false).fanout dart
  let root := (rootWordContainingPortProgram physicalRootPortBits).comp (mark.fanout roots)
  let geometry := bindings.fanout (constant input Strips ([],[]))
  exact copiedRootLayoutProgram.comp (geometry.fanout ((root.fanout site).fanout
      (constant input (listBitEncoding N_initialLiveHostLayouts) [])))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_initialLiveHostLayouts := FieldedNonzeroConnectedInput D.residuePalette
abbrev SourceBits_initialLiveHostLayouts := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input_initialLiveHostLayouts D) := x.val.val.val.val.graph
private abbrev source (x : Input_initialLiveHostLayouts D) := publicBlockFaceMap (graph D x)
private abbrev negative (x : Input_initialLiveHostLayouts D) := (publicNegativeRoster (graph D x)).length

/-- The program seeding the layout directory. -/
def framedInitialLiveHostLayoutsProgram : Program (Input_initialLiveHostLayouts D) LiveHostSlotDirectory (SourceBits_initialLiveHostLayouts D)
    liveHostSlotDirectoryBits := by
  let sites := listBitEncoding Socket_initialLiveHostLayouts
  let hosts := listBitEncoding sites
  let roots := listBitEncoding (checkerboardInitialRootBits D.presentation)
  let tail := prodBitEncoding sites hosts
  let old := fieldedCheckerboardInitialRosterProgram D.residuePalette
  let roster := (projectSecond fieldedCheckerboardInitialRowsBits
      (checkerboardInitialRosterBits D.presentation)).comp old
  let faces := (projectSecond sites tail).comp
    ((projectSecond (prodBitEncoding roots roots) (prodBitEncoding sites tail)).comp roster)
  let contours := (consFramedList sites).comp (((projectFirst sites hosts).comp faces).fanout
    ((projectSecond sites hosts).comp faces))
  let corners := (flattenFramedList Socket_initialLiveHostLayouts).comp contours
  let context := (fieldedInitialDecoratedRootContourProgram D.residuePalette).fanout
    (framedInitialFringeDirectoryProgram D)
  let keys := (mapFramedList (sumInl Socket_initialLiveHostLayouts (sumBitEncoding N_initialLiveHostLayouts N_initialLiveHostLayouts))).comp corners
  let codes := (retainedWordRow originalCornerLayoutProgram).comp (context.fanout corners)
  exact keys.fanout codes

attribute [local irreducible] fieldedCheckerboardInitialRosterProgram publicBoundaryDiscMap
  framedInitialBoundHostStateProgram

attribute [local irreducible] framedInitialLiveHostLayoutsProgram fieldedNonzeroConnectedSeedProgram

end SymPlGH.Record
