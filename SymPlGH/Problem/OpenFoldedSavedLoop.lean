module

public import SymPlGH.Problem.Degree.DegreeTwoSavedWordReplay
public import SymPlGH.Problem.Folded.FoldedWhiteLoopWords
public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf

/-!
# Write the whole folded loop from the cleared stem and saved host

The stem is the word at the printed entry in the returned corner
directory. The saved owner supplies the complete host word. One
concatenation joins these words, keeping the host handle available
at the exterior corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_openFoldedSavedLoop := natBitEncoding
abbrev B_openFoldedSavedLoop := boolBitEncoding
abbrev Addresses_openFoldedSavedLoop := listBitEncoding N_openFoldedSavedLoop
abbrev W_openFoldedSavedLoop := addressedWordBits
abbrev OpenFoldedSavedLoop.Step := fieldedCheckerboardStepBits
open OpenFoldedSavedLoop
abbrev OpenFoldedSavedLoop.Archive := savedHostArchiveWordInputBits
abbrev Input_openFoldedSavedLoop := prodBitEncoding Step (prodBitEncoding Addresses_openFoldedSavedLoop Archive)

/-- Read the paid entry stem and the actual saved owner, then
write their ordered concatenation on the same word table. -/
def foldedWhiteSavedLoopWordsProgram : Program
    (FieldedCheckerboardStep × (List ℕ × SavedHostArchiveWordInput))
    FoldedWhiteLoopWords Input_openFoldedSavedLoop foldedWhiteLoopWordsBits := by
  let rest := prodBitEncoding N_openFoldedSavedLoop (prodBitEncoding N_openFoldedSavedLoop B_openFoldedSavedLoop)
  let flags := foldedWhiteStepSlotsProgram.comp (projectFirst Step (prodBitEncoding Addresses_openFoldedSavedLoop Archive))
  let entry := (projectFirst N_openFoldedSavedLoop rest).comp flags
  let data := projectSecond Step (prodBitEncoding Addresses_openFoldedSavedLoop Archive)
  let corners := (projectFirst Addresses_openFoldedSavedLoop Archive).comp data
  let stem := (selectFramedListGetD N_openFoldedSavedLoop 0).comp (entry.fanout corners)
  let host := savedHostArchiveWordProgram.comp ((projectSecond Addresses_openFoldedSavedLoop Archive).comp data)
  let loop := groupedWordConsProgram.comp (host.fanout stem)
  exact ((projectFirst W_openFoldedSavedLoop N_openFoldedSavedLoop).comp loop).fanout
    (stem.fanout (((projectSecond W_openFoldedSavedLoop N_openFoldedSavedLoop).comp host).fanout ((projectSecond W_openFoldedSavedLoop N_openFoldedSavedLoop).comp loop)))

attribute [local irreducible] savedHostArchiveWordProgram groupedWordConsProgram foldedWhiteStepSlotsProgram

end SymPlGH.Record
