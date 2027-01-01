module

public import SymPlGH.Problem.ArchivedHostLeafPaths
public import SymPlGH.Problem.AddressedPostorderTape

/-!
# Expand the original host instructions in archive order

The mixed host uses the common addressed postorder reader
with its decoder-fringe instruction alphabet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The bit encoding of host tokens. -/
abbrev archivedHostTokenBits := layeredHostInstructionBits archivedHostFringeBits
/-- The bit encoding of the sum of `archivedHostTokenBits` and `natBitEncoding`. -/
abbrev archivedHostLocalInstructionBits := sumBitEncoding archivedHostTokenBits natBitEncoding

/-- Read one local contour against the bank of resolved owner tapes. -/
def archivedHostExpandLocalRowProgram :=
  AddressedPostorder.resolveRowProgram archivedHostTokenBits

private theorem readInstruction_host (read : ℕ → List ArchivedHostToken) :
    AddressedPostorder.readInstruction read = readArchivedHostInstruction read := by
  funext inst
  cases inst <;> rfl

/-- The expansion program expands a local host row using the earlier postorders. -/
theorem archivedHostExpandLocalRowProgram_run (prior : List (List ArchivedHostToken))
    (row : List ArchivedHostLocalInstruction) :
    archivedHostExpandLocalRowProgram.run (prior,row) =
      row.flatMap (readArchivedHostInstruction (fun owner => prior[owner]?.getD [])) := by
  simpa only [archivedHostExpandLocalRowProgram,readInstruction_host] using
    AddressedPostorder.resolveRowProgram_run archivedHostTokenBits prior row

/-- A guarded standard polynomial-time scan of the saved rows. -/
def archivedHostPostordersProgram :=
  AddressedPostorder.postordersProgram archivedHostTokenBits

end SymPlGH.Record
