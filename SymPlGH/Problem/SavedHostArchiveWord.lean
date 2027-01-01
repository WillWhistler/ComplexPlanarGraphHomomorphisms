module

public import SymPlGH.Problem.SavedHostWordProgram
public import SymPlGH.Problem.ArchivedHostPhysicalTrees
public import SymPlGH.Problem.Degree.DegreeTwoPairedSavedArchive

/-!
# Compile the original passage at the newly written host owner

The root is read from the same resolved archive row as the placed
saved tree. The original word addresses in that row and the old
strip register determine the complete native passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_savedHostArchiveWord := natBitEncoding
abbrev Row_savedHostArchiveWord := listBitEncoding archivedHostLocalInstructionBits
abbrev SavedHostArchiveWord.Archive := listBitEncoding Row_savedHostArchiveWord
open SavedHostArchiveWord
abbrev SavedHostArchiveWord.Tape := listBitEncoding archivedHostTokenBits
abbrev Ref_savedHostArchiveWord := prodBitEncoding Archive N_savedHostArchiveWord
abbrev SavedHostArchiveWord.Old := prodBitEncoding addressedWordBits savedHostWordRosterBits
abbrev SavedHostArchiveWord.Out := prodBitEncoding addressedWordBits N_savedHostArchiveWord

/-- The input of the saved host archive word: the archive rows with the owner handle, and the
    addressed word with its roster. -/
abbrev SavedHostArchiveWordInput := (List (List ArchivedHostLocalInstruction) × ℕ) ×
    (AddressedWord × SavedHostWordRoster)
/-- The bit encoding of `SavedHostArchiveWordInput`, as pairs of `Ref` and `Old`. -/
abbrev savedHostArchiveWordInputBits : BitEncoding SavedHostArchiveWordInput := prodBitEncoding Ref_savedHostArchiveWord Old

/-- The selected owner retains its chronological address. Its
complete postorder emits one compressed native word. -/
def savedHostArchiveWordProgram : Program SavedHostArchiveWordInput (AddressedWord × ℕ) savedHostArchiveWordInputBits
    Out := by
  let selected := projectFirst Ref_savedHostArchiveWord Old
  let rows := (projectFirst Archive N_savedHostArchiveWord).comp selected
  let owner := (projectSecond Archive N_savedHostArchiveWord).comp selected
  let postorders := archivedHostPostordersProgram.comp rows
  let tape := (selectFramedListGetD Tape []).comp (owner.fanout postorders)
  exact savedHostWordProgram.comp ((projectSecond Ref_savedHostArchiveWord Old).fanout tape)

end SymPlGH.Record
