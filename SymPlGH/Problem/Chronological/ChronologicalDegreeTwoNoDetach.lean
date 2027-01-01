module

public import SymPlGH.Problem.Fielded.FieldedChronologicalDegreeTwo
public import SymPlGH.Problem.Fielded.FieldedBlackLeafRetirement
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoJoinedOwners

/-!
# The original roots at a printed degree-two transition

The three affected primal trees join one next live tree. Its
four joining arms have the same original flags as the paid
retirement row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open Equiv Equiv.Perm SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x
private abbrev prefixAt (x : Input R) (clock : ℕ) :=
  fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock ())

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
