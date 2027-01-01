module

public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoRootRoster
/-!
# Count the actual degree-two root splice

The three selected rows are found by singleton filters on the
old table. The two opposite rows combine after removing their
named flags. The centre is emitted separately from the live rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram degreeTwoStepRootRosterProgram

end SymPlGH.Record
