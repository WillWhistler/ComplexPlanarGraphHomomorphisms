module

public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import Mathlib.Data.List.Forall2

/-!
# The terminal old-only coefficient roots

Read the stable owner keys in the actual old site's order. The scan fails
if any live site has no coefficient row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_terminalFoldedCoefficientKeys := natBitEncoding
private abbrev B := boolBitEncoding
abbrev Keys_terminalFoldedCoefficientKeys := listBitEncoding N_terminalFoldedCoefficientKeys
abbrev Key_terminalFoldedCoefficientKeys := optionBitEncoding N_terminalFoldedCoefficientKeys
abbrev TerminalFoldedCoefficientKeys.Index := listBitEncoding Key_terminalFoldedCoefficientKeys
open TerminalFoldedCoefficientKeys
abbrev TerminalFoldedCoefficientKeys.Owners := numberedFoldedReplayOwnersBits
private abbrev Coefficients := foldedSubdivisionCoefficientIndexBits
abbrev TerminalFoldedCoefficientKeys.Store := foldedOwnerRecipeStoreBits
abbrev TerminalFoldedCoefficientKeys.Archive := foldedOwnerRecipeArchiveBits
abbrev TerminalFoldedCoefficientKeys.SourceRows := foldedOwnerSourceArchiveBits
abbrev TerminalFoldedCoefficientKeys.Cups := prodBitEncoding N_terminalFoldedCoefficientKeys (listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits))
abbrev TerminalFoldedCoefficientKeys.Selected := optionBitEncoding Keys_terminalFoldedCoefficientKeys

def liveCoefficientKeyProgram : Program (Option ℕ × ℕ) (Option ℕ)
    (prodBitEncoding Key_terminalFoldedCoefficientKeys N_terminalFoldedCoefficientKeys) Key_terminalFoldedCoefficientKeys := by
  let input := prodBitEncoding Key_terminalFoldedCoefficientKeys N_terminalFoldedCoefficientKeys
  let key := projectFirst Key_terminalFoldedCoefficientKeys N_terminalFoldedCoefficientKeys
  let limit := projectSecond Key_terminalFoldedCoefficientKeys N_terminalFoldedCoefficientKeys
  let existsKey := (optionIsSome N_terminalFoldedCoefficientKeys).comp key
  let fits := lessThan.comp (((optionGetD N_terminalFoldedCoefficientKeys 0).comp key).fanout limit)
  exact (selectByBool Key_terminalFoldedCoefficientKeys).comp ((andBoolProgram.comp (existsKey.fanout fits)).fanout
    (key.fanout (constant input Key_terminalFoldedCoefficientKeys none)))

/-- The program that reads the roots of the terminal old-only coefficients from the replay owners,
    or reports failure. -/
def terminalFoldedCoefficientKeysProgram :
    Program NumberedFoldedReplayOwners (Option (List ℕ)) Owners Selected := by
  let current := liveFoldedReplayOwnersCoefficientsProgram.comp (projectFirst liveFoldedReplayOwnersBits Keys_terminalFoldedCoefficientKeys)
  let sites := projectSecond liveFoldedReplayOwnersBits Keys_terminalFoldedCoefficientKeys
  let compact := foldedCoefficientWindowPriorProgram.comp (current.fanout sites)
  let entries := (projectFirst (prodBitEncoding Store Index) Cups).comp compact
  let keys := (projectSecond Store Index).comp entries
  let rows := (projectFirst Archive SourceRows).comp ((projectFirst Store Index).comp entries)
  let limit := (lengthFramedList foldedOwnerRecipeEntryBits).comp rows
  let inspect := liveCoefficientKeyProgram.comp (swapProduct N_terminalFoldedCoefficientKeys Key_terminalFoldedCoefficientKeys)
  let chosen := (retainedWordRow inspect).comp (limit.fanout keys)
  let valid := (allBoolFramedListProgram.comp (mapFramedList (optionIsSome N_terminalFoldedCoefficientKeys))).comp chosen
  let present := (optionSome Keys_terminalFoldedCoefficientKeys).comp ((compactOptionFramedList N_terminalFoldedCoefficientKeys 0).comp chosen)
  exact (selectByBool Selected).comp (valid.fanout (present.fanout (constant Owners Selected none)))

private theorem all_present (rows : List (Option ℕ)) :
    allBoolFramedListProgram.run (rows.map Option.isSome) = rows.all Option.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [allBoolFramedListProgram_eq_true_iff,List.forall_mem_map,List.all_eq_true]

end SymPlGH.Record
