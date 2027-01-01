module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive

/-!
# Live occupied owner rows and their immutable recipe archive
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Physical owner sites index the live rows. Recipe references
and source provenance retain their previous entries across a move. -/
abbrev LiveFoldedOwners := FoldedOwnerRecipeStore × List FoldedOwnerVacuumRow

/-- The bit encoding of `LiveFoldedOwners`. -/
abbrev liveFoldedOwnersBits : BitEncoding LiveFoldedOwners :=
  prodBitEncoding foldedOwnerRecipeStoreBits (listBitEncoding foldedOwnerVacuumRowBits)

end SymPlGH.Record
