module

public import SymPlGH.Problem.ArchivedHostPostorderProgram
public import SymPlGH.Problem.AddressedPostorderBound

/-!
# Bound the expanded instructions of a mixed host archive

The common single-use archive bound applies to the original
host instructions and their earlier owner numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

/-- The earlier owner references in the exact local row order. -/
def archivedHostRowReferences (row : List ArchivedHostLocalInstruction) : List ℕ :=
  row.filterMap Sum.getRight?

/-- The sequence of all references emitted by the archived rows. -/
def archivedHostReferences (rows : List (List ArchivedHostLocalInstruction)) : List ℕ :=
  rows.flatMap archivedHostRowReferences

/-- Every reference is to an owner already appended. -/
def ArchivedHostEarlierReferences (rows : List (List ArchivedHostLocalInstruction)) : Prop :=
  ∀ i (row : List ArchivedHostLocalInstruction), rows[i]? = some row →
    ∀ owner ∈ archivedHostRowReferences row, owner < i

end SymPlGH.Record
