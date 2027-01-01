module

public import SymPlGH.Problem.Degree.DegreeTwoPairedSavedArchive

/-!
# Save the tip and the transferred hub fringe factor

The inverse host interval ends at the retired entry. The inward
COPY factor follows the tip interval and is stored on its own
original decoder paths. The paired banks refer to this interval
with one shared owner number.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_openFoldedInteriorArchive := natBitEncoding
abbrev OpenFoldedInteriorArchive.Place := archivedHostLocalSlotBits
open OpenFoldedInteriorArchive
abbrev OpenFoldedInteriorArchive.Token := archivedHostLocalInstructionBits
abbrev OpenFoldedInteriorArchive.Tape := listBitEncoding Token
abbrev OpenFoldedInteriorArchive.Projected := listBitEncoding projectedHostTokenBits
abbrev OpenFoldedInteriorArchive.Arc := prodBitEncoding Place Projected
abbrev Input_openFoldedInteriorArchive := prodBitEncoding Arc Place
abbrev OpenFoldedInteriorArchive.Archives := prodBitEncoding (listBitEncoding Tape)
  (listBitEncoding (listBitEncoding projectedHostLocalInstructionBits))

def finishProduct : ArchivedHostLocalInstruction := .inl (.inr (.inr ((),[])))

/-- Compile the bounded host interval with the original tip in
its numbered slot, followed by the moved hub fringe factor. -/
def foldedWhiteInteriorInstructionsProgram : Program
    ((ArchivedHostLocalSlot × List ProjectedHostToken) × ArchivedHostLocalSlot)
    (List ArchivedHostLocalInstruction) Input_openFoldedInteriorArchive Tape := by
  let tip := degreeTwoSavedRootInstructionsProgram.comp (projectFirst Arc Place)
  let moved := archivedHostLocalSlotProgram.comp (projectSecond Arc Place)
  let endOfProduct := constant Input_openFoldedInteriorArchive Tape [finishProduct]
  exact (appendFramedList Token).comp (tip.fanout ((appendFramedList Token).comp (moved.fanout endOfProduct)))

/-- The input of the interior archive: the archived and projected host instruction rows, together
    with the tip and hub fringe data. -/
abbrev FoldedWhiteInteriorArchiveInput :=
  (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
    ((ArchivedHostLocalSlot × List ProjectedHostToken) × ArchivedHostLocalSlot)

/-- The bit encoding of `FoldedWhiteInteriorArchiveInput`, as pairs of `Archives` and `Input`. -/
abbrev foldedWhiteInteriorArchiveInputBits : BitEncoding FoldedWhiteInteriorArchiveInput :=
  prodBitEncoding Archives Input_openFoldedInteriorArchive

/-- The program that appends the tip and the transferred hub fringe factor to the host archives and
    returns the new handle with the archives. -/
def foldedWhiteInteriorArchiveProgram : Program FoldedWhiteInteriorArchiveInput
    (ℕ × (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))
    foldedWhiteInteriorArchiveInputBits (prodBitEncoding N_openFoldedInteriorArchive Archives) :=
  appendLiteralHostArchiveProgram.comp
    ((projectFirst Archives Input_openFoldedInteriorArchive).fanout (foldedWhiteInteriorInstructionsProgram.comp (projectSecond Archives Input_openFoldedInteriorArchive)))

end SymPlGH.Record
