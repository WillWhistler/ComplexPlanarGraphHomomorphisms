module

public import SymPlGH.Problem.OpenFoldedRootStorage
public import SymPlGH.Problem.Live.LiveHostLayoutFit
public import SymPlGH.Problem.Live.LiveCornerLayoutRefresh
public import SymPlGH.Problem.Fielded.FieldedRootRosterCounts

/-!
# Refresh the surviving layouts after the folded decoder graft

The same paid decoder fills the original hub socket and extends
the fringe directory. The new host passage keeps its saved owner
in the projected successor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_openFoldedRootLayouts := natBitEncoding
abbrev OpenFoldedRootLayouts.Step := fieldedCheckerboardStepBits
open OpenFoldedRootLayouts
abbrev OpenFoldedRootLayouts.Roots := rootRosterBits
abbrev OpenFoldedRootLayouts.Storage := hostOccurrenceStorageBits
abbrev OpenFoldedRootLayouts.Bound := boundHostStateBits
abbrev OpenFoldedRootLayouts.Layouts := liveHostSlotDirectoryBits
abbrev OpenFoldedRootLayouts.Paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
abbrev OpenFoldedRootLayouts.Code := prodBitEncoding Step (prodBitEncoding Roots N_openFoldedRootLayouts)
abbrev OpenFoldedRootLayouts.Banks := prodBitEncoding (prodBitEncoding Storage Bound) (prodBitEncoding Layouts Paths)
abbrev Input_openFoldedRootLayouts := prodBitEncoding Code Banks
abbrev Output_openFoldedRootLayouts := prodBitEncoding Roots (prodBitEncoding Bound Layouts)

/-- The input of the root layout refresh: the fielded step, the root roster with its register, and
    the host storage and state. -/
abbrev FoldedWhiteRootLayoutsInput :=
  (FieldedCheckerboardStep × (RootRoster × ℕ)) × ((HostOccurrenceStorage × BoundHostState) ×
    (LiveHostSlotDirectory × (DecoderStripPaths × DecoderStripPaths)))

/-- The output of the root layout refresh: the root roster, the bound host state and the live slot
    directory. -/
abbrev FoldedWhiteRootLayoutsOutput := RootRoster × (BoundHostState × LiveHostSlotDirectory)

/-- Use the installed host and the paid decoder word to produce
their common root and layout directories. -/
def foldedWhiteRootLayoutsProgram : Program FoldedWhiteRootLayoutsInput FoldedWhiteRootLayoutsOutput Input_openFoldedRootLayouts Output_openFoldedRootLayouts := by
  let code := projectFirst Code Banks
  let banks := projectSecond Code Banks
  let stores := (projectFirst (prodBitEncoding Storage Bound) (prodBitEncoding Layouts Paths)).comp banks
  let prior := (projectFirst Storage Bound).comp stores
  let next := (projectSecond Storage Bound).comp stores
  let storage := (projectFirst Storage boundHostRosterBits).comp next
  let hostRows := (projectSecond Storage boundHostRosterBits).comp next
  let sockets := (projectSecond (prodBitEncoding Storage Bound) (prodBitEncoding Layouts Paths)).comp banks
  let oldLayouts := (projectFirst Layouts Paths).comp sockets
  let paths := (projectSecond Layouts Paths).comp sockets
  let rootCode := (projectSecond Step (prodBitEncoding Roots N_openFoldedRootLayouts)).comp code
  let roots := (projectFirst Roots N_openFoldedRootLayouts).comp rootCode
  let word := (projectSecond Roots N_openFoldedRootLayouts).comp rootCode
  let install := foldedWhiteRootStorageProgram.comp
    (((projectFirst Step (prodBitEncoding Roots N_openFoldedRootLayouts)).comp code).fanout
      (roots.fanout (storage.fanout word)))
  let outputRoots := (projectFirst Roots Storage).comp install
  let outputStorage := (projectSecond Roots Storage).comp install
  let added := liveHostSlotDirectoryExtendStorageProgram.comp (oldLayouts.fanout (prior.fanout outputStorage))
  let fringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp outputStorage
  let physical := (flattenFramedList boundHostSlotBits).comp hostRows
  let refresh := liveCornerLayoutRefreshProgram.comp
    (((outputRoots.fanout fringe).fanout paths).fanout (physical.fanout added))
  exact outputRoots.fanout ((outputStorage.fanout hostRows).fanout refresh)

attribute [local irreducible] foldedWhiteRootStorageProgram liveHostSlotDirectoryExtendStorageProgram
    liveCornerLayoutRefreshProgram

end SymPlGH.Record
