module

public import SymPlGH.Problem.ArchivedHostInstructionBound
public import SymPlGH.Problem.ArchivedHostPostorderProgram

/-!
# Read the checked postorder of each actual archived host

Serialize the physical slots in their original row order.
The interpreter uses only earlier allocated addresses. Its
polynomial frame cap follows from the original owner budget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Record.SavedHostTree

variable {storage : HostOccurrenceStorage} {archive : SelectedHostArchive}
  (earlier : archive.PredecessorsRead) (placed : SavedHostSlotPlacements storage archive)

private abbrev Row := listBitEncoding archivedHostLocalInstructionBits
private abbrev Input := listBitEncoding Row

/-- The direct source tape of each original archive owner. -/
def archivedHostLocalRows : List (List ArchivedHostLocalInstruction) :=
  List.ofFn fun i : Fin archive.length =>
    localOwnerInstructions placed i.val archive[i.val].1 archive[i.val].2 (List.getElem?_eq_getElem i.isLt)

/-- There is one archived host local row per archive entry. -/
@[simp] theorem archivedHostLocalRows_length : (archivedHostLocalRows placed).length = archive.length :=
  List.length_ofFn

end SymPlGH.Record
