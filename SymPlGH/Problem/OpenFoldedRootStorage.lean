module

public import SymPlGH.Problem.OpenFoldedRootSplice
public import SymPlGH.Problem.RootShoreMoves
public import SymPlGH.Problem.BoundHostArchiveCensus
public import Mathlib.Data.List.Perm.Subperm
/-!
# Allocate the folded decoder at the original surviving root

The directory receives the folded decoder's word and the shore
of the old entry. Its new occurrence is written in that entry
after the inward fringe transfer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_openFoldedRootStorage := natBitEncoding
abbrev B_openFoldedRootStorage := boolBitEncoding
abbrev OpenFoldedRootStorage.Step := fieldedCheckerboardStepBits
open OpenFoldedRootStorage
abbrev OpenFoldedRootStorage.Roots := rootRosterBits
abbrev OpenFoldedRootStorage.Root := rootFringeDirectoryBits
abbrev OpenFoldedRootStorage.Passages := listBitEncoding hostPassageBindingBits
abbrev OpenFoldedRootStorage.Storage := hostOccurrenceStorageBits
abbrev Data_openFoldedRootStorage := prodBitEncoding Roots (prodBitEncoding Storage N_openFoldedRootStorage)
abbrev Input_openFoldedRootStorage := prodBitEncoding Step Data_openFoldedRootStorage
abbrev Output_openFoldedRootStorage := prodBitEncoding Roots Storage

/-- The input of the folded root storage allocation: the fielded step, the root roster, the host
    storage and the register. -/
abbrev FoldedWhiteRootStorageInput := FieldedCheckerboardStep × (RootRoster × (HostOccurrenceStorage × ℕ))

/-- Add one paid decoder in the root-fringe directory, keeping
every earlier host passage and writing the same new occurrence in
the cropped hub. -/
def foldedWhiteRootStorageProgram : Program FoldedWhiteRootStorageInput (RootRoster × HostOccurrenceStorage)
    Input_openFoldedRootStorage Output_openFoldedRootStorage := by
  let step := projectFirst Step Data_openFoldedRootStorage
  let data := projectSecond Step Data_openFoldedRootStorage
  let roots := (projectFirst Roots (prodBitEncoding Storage N_openFoldedRootStorage)).comp data
  let payment := (projectSecond Roots (prodBitEncoding Storage N_openFoldedRootStorage)).comp data
  let storage := (projectFirst Storage N_openFoldedRootStorage).comp payment
  let directory := (projectFirst Root Passages).comp storage
  let handles := (projectFirst (listBitEncoding N_openFoldedRootStorage) (listBitEncoding B_openFoldedRootStorage)).comp directory
  let fresh := (lengthFramedList N_openFoldedRootStorage).comp handles
  let newRoots := openFoldedWhiteRootRosterProgram.comp ((step.fanout roots).fanout fresh)
  let flags := foldedWhiteStepSlotsProgram.comp step
  let entry := (projectFirst N_openFoldedRootStorage (prodBitEncoding N_openFoldedRootStorage (prodBitEncoding N_openFoldedRootStorage B_openFoldedRootStorage))).comp flags
  let shore := (ofFiniteDomain B_openFoldedRootStorage B_openFoldedRootStorage Bool.not).comp (parity.comp entry)
  let word := (projectSecond Storage N_openFoldedRootStorage).comp payment
  let paid := appendRootFringeBindingProgram.comp (directory.fanout (shore.fanout word))
  exact newRoots.fanout (paid.fanout ((projectSecond Root Passages).comp storage))

attribute [local irreducible] foldedWhiteStepSlotsProgram openFoldedWhiteRootRosterProgram

end SymPlGH.Record
