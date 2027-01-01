module

public import SymPlGH.Problem.Degree.DegreeTwoCentreLayout
public import SymPlGH.Problem.OpenFoldedInwardLayout

/-!
# Read the two COPY factors of the open folded host

The inward factor uses its entry-fan paths. The tip uses the
current paths at its original socket. Both read the same entering
fringe occurrence directory.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_openFoldedArchiveLayouts := natBitEncoding
abbrev B_openFoldedArchiveLayouts := boolBitEncoding
abbrev OpenFoldedArchiveLayouts.Step := fieldedCheckerboardStepBits
open OpenFoldedArchiveLayouts
abbrev OpenFoldedArchiveLayouts.Roots := rootRosterBits
abbrev OpenFoldedArchiveLayouts.Clock := prodBitEncoding Step N_openFoldedArchiveLayouts
abbrev OpenFoldedArchiveLayouts.Place := archivedHostLocalSlotBits
abbrev OpenFoldedArchiveLayouts.Binding := rootFringeDirectoryBits
abbrev Path_openFoldedArchiveLayouts := decoderStripPathsBits
abbrev OpenFoldedArchiveLayouts.Paths := prodBitEncoding Path_openFoldedArchiveLayouts Path_openFoldedArchiveLayouts
abbrev OpenFoldedArchiveLayouts.Visits := prodBitEncoding Path_openFoldedArchiveLayouts Paths
abbrev Data_openFoldedArchiveLayouts := prodBitEncoding (prodBitEncoding Roots Binding) Visits
abbrev Input_openFoldedArchiveLayouts := prodBitEncoding Clock Data_openFoldedArchiveLayouts

def foldedWhiteTipDartProgram : Program FieldedCheckerboardStep ℕ Step N_openFoldedArchiveLayouts :=
  (projectFirst N_openFoldedArchiveLayouts (prodBitEncoding N_openFoldedArchiveLayouts B_openFoldedArchiveLayouts)).comp
    ((projectSecond N_openFoldedArchiveLayouts (prodBitEncoding N_openFoldedArchiveLayouts (prodBitEncoding N_openFoldedArchiveLayouts B_openFoldedArchiveLayouts))).comp foldedWhiteStepSlotsProgram)

attribute [local irreducible] foldedWhiteStepSlotsProgram

/-- The input of the archive layout read of the open folded host: the fielded step, the root roster
    and fringe directory, and the decoder strip data. -/
abbrev FoldedWhiteArchiveLayoutsInput :=
  (FieldedCheckerboardStep × ℕ) ×
    ((RootRoster × RootFringeDirectory) × (DecoderStripPaths × (DecoderStripPaths × DecoderStripPaths)))

/-- The bit encoding of `FoldedWhiteArchiveLayoutsInput`. -/
abbrev foldedWhiteArchiveLayoutsInputBits : BitEncoding FoldedWhiteArchiveLayoutsInput := Input_openFoldedArchiveLayouts

/-- Construct the tip and inward layouts on the same original
numbered sockets and their two chronological path snapshots. -/
def foldedWhiteArchiveLayoutsProgram : Program FoldedWhiteArchiveLayoutsInput
    (ArchivedHostLocalSlot × ArchivedHostLocalSlot) Input_openFoldedArchiveLayouts (prodBitEncoding Place Place) := by
  let clock := projectFirst Clock Data_openFoldedArchiveLayouts
  let pathRows := (projectSecond (prodBitEncoding Roots Binding) Visits).comp (projectSecond Clock Data_openFoldedArchiveLayouts)
  let roots := (projectFirst (prodBitEncoding Roots Binding) Visits).comp (projectSecond Clock Data_openFoldedArchiveLayouts)
  let atTip := (numberedCornerLayoutProgram foldedWhiteTipDartProgram).comp
    (clock.fanout (roots.fanout ((projectSecond Path_openFoldedArchiveLayouts Paths).comp pathRows)))
  let step := (projectFirst Step N_openFoldedArchiveLayouts).comp clock
  let negative := (projectSecond Step N_openFoldedArchiveLayouts).comp clock
  let atEntry := foldedWhiteInwardLayoutProgram.comp
    (((step.fanout ((projectFirst Roots Binding).comp roots)).fanout negative).fanout
      (((projectSecond Roots Binding).comp roots).fanout ((projectFirst Path_openFoldedArchiveLayouts Paths).comp pathRows)))
  exact atTip.fanout atEntry

end SymPlGH.Record
