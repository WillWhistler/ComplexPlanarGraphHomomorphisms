module

public import SymPlGH.Problem.Initial.InitialFoldedOwnerRecipeStore
public import SymPlGH.Problem.Folded.FoldedSubdivisionCoefficients

/-!
# Extend the emitted entrance coefficients with measured cups

Original coefficient leaves keep the physical site keys from the
official query. The auxiliary cup catalogue uses the range after
that full emitted atlas.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.Record SymPlGH SymPlGH.Complexity.Structured

variable {l r : ℕ} (P : Presentation l r)

private abbrev Query := prodBitEncoding (entranceSquarePaidQueryInputBits P)
  (listBitEncoding foldedOwnerVacuumRowBits)
private abbrev Window := foldedSubdivisionWordInputBits

end SymPlGH.TwoSorted.NativeSourceOneRoster
