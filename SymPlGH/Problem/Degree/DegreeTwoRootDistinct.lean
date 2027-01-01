module

public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay

/-!
# Distinct decorated slots under the measured degree-two splice

The two opposite roots are separate old rows. Removing their
selected flags and splicing the two cut contours takes only old
slots, with each original slot still used atail most once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram degreeTwoStepRootRosterProgram

end SymPlGH.Record
