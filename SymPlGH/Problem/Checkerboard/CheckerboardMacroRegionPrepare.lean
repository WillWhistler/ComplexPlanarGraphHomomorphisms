module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroRegionRim
public import SymPlGH.Problem.Folded.FoldedRegionCutPrepare

/-!
# Prepare an archive region on the selected macro rim

Use the entering coefficient index, ordered boundary selection and
issued cup window on the same subdivided macro placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A request to prepare an archive region. -/
abbrev CheckerboardMacroRegionRequest :=
  (NumberedFoldedReplayOwners × CheckerboardMacroPlacement) ×
    (CheckerboardMacroRimSelection × FoldedSubdivisionWordInput)

abbrev CheckerboardMacroRegionPrepare.Owners := numberedFoldedReplayOwnersBits
open CheckerboardMacroRegionPrepare
abbrev CheckerboardMacroRegionPrepare.Macro := checkerboardMacroPlacementBits
abbrev CheckerboardMacroRegionPrepare.Selection := checkerboardMacroRimSelectionBits
abbrev CheckerboardMacroRegionPrepare.Window := foldedSubdivisionWordInputBits
abbrev CheckerboardMacroRegionPrepare.Names := listBitEncoding natBitEncoding

/-- The bit encoding of `CheckerboardMacroRegionRequest`. -/
abbrev checkerboardMacroRegionRequestBits : BitEncoding CheckerboardMacroRegionRequest :=
  prodBitEncoding (prodBitEncoding Owners Macro) (prodBitEncoding Selection Window)

/-- Use the finite seal on the exact macro rows. Its old
coefficient index also determines the original body site prefix. -/
def checkerboardMacroPrepareRegionProgram :
    Program CheckerboardMacroRegionRequest (Option FoldedRegionPreparedCut)
      checkerboardMacroRegionRequestBits (optionBitEncoding foldedRegionPreparedCutBits) := by
  let entered := projectFirst (prodBitEncoding Owners Macro) (prodBitEncoding Selection Window)
  let chosen := projectSecond (prodBitEncoding Owners Macro) (prodBitEncoding Selection Window)
  let old := (projectFirst Owners Macro).comp entered
  let placed := (projectSecond Owners Macro).comp entered
  let owners := (projectSecond liveFoldedReplayOwnersBits Names).comp old
  let read := (placed.fanout owners).fanout ((projectFirst Selection Window).comp chosen)
  let rim := checkerboardMacroFoldedRegionRimRowsProgram.comp read
  let rotations := checkerboardMacroBodyRotationsProgram.comp read
  let window := (projectSecond Selection Window).comp chosen
  exact foldedRegionPrepareNumberedCutProgram.comp (old.fanout (rim.fanout (rotations.fanout window)))

attribute [local irreducible] foldedRegionPrepareNumberedCutProgram
  checkerboardMacroFoldedRegionRimRowsProgram checkerboardMacroBodyRotationsProgram

end SymPlGH.Record
