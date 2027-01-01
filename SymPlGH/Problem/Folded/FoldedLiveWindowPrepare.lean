module

public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldLiveOwners
public import SymPlGH.Problem.Live.LiveFoldedReplayOwners
public import SymPlGH.Problem.Folded.FoldedMeasuredOwnerNames

/-!
# Prepare the live owner update at a measured folded cut

The entering numbered old-only graph names stable owners. Its measured
body and signed word window supply the exact compact coefficient index
used for the cut. The stable names remain available for retirement.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2400

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The live replay owners with a list of numbers. -/
abbrev NumberedFoldedReplayOwners := LiveFoldedReplayOwners × List ℕ

/-- A measured live window. -/
abbrev FoldedLiveMeasuredWindow := (RationalBodyGraftInput × List BodyEdit) ×
  ((List FoldedVacuumSource × List FoldedVacuumSource) × FoldedSubdivisionWordInput)

abbrev N_foldedLiveWindowPrepare := natBitEncoding
abbrev Sites_foldedLiveWindowPrepare := listBitEncoding N_foldedLiveWindowPrepare
abbrev FoldedLiveWindowPrepare.Sources := listBitEncoding foldedVacuumSourceBits
open FoldedLiveWindowPrepare
abbrev FoldedLiveWindowPrepare.Roster := prodBitEncoding Sources Sources
abbrev Body_foldedLiveWindowPrepare := foldedOwnerRecipeBodyBits
private abbrev Store := foldedOwnerRecipeStoreBits
private abbrev Index := listBitEncoding (optionBitEncoding N_foldedLiveWindowPrepare)
private abbrev Cups := listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits)
private abbrev Catalogue := prodBitEncoding N_foldedLiveWindowPrepare Cups
abbrev FoldedLiveWindowPrepare.Window := foldedSubdivisionWordInputBits
abbrev FoldedLiveWindowPrepare.Original := liveFoldedReplayOwnersBits
private abbrev B := rationalBodyGraftInputEncoding
private abbrev Edits := listBitEncoding (prodBitEncoding N_foldedLiveWindowPrepare (prodBitEncoding N_foldedLiveWindowPrepare Sites_foldedLiveWindowPrepare))

/-- The bit encoding of `NumberedFoldedReplayOwners`, as pairs of `Original` and `Sites`. -/
abbrev numberedFoldedReplayOwnersBits : BitEncoding NumberedFoldedReplayOwners :=
  prodBitEncoding Original Sites_foldedLiveWindowPrepare

/-- The bit encoding of `FoldedLiveMeasuredWindow`. -/
abbrev foldedLiveMeasuredWindowBits : BitEncoding FoldedLiveMeasuredWindow :=
  prodBitEncoding Body_foldedLiveWindowPrepare (prodBitEncoding Roster Window)

private abbrev Entered := numberedFoldedReplayOwnersBits
private abbrev Measured := foldedLiveMeasuredWindowBits

attribute [local irreducible] persistentFoldedSubdivisionCoefficientIndexProgram
  foldedRetiredOwnerNamesProgram foldedCoefficientWindowPriorProgram

end SymPlGH.Record
