module

public import SymPlGH.Problem.Chronological.ChronologicalBigonSuccessor
public import SymPlGH.Problem.Chronological.ChronologicalBlackBigonPorts

/-!
# The black bigon on the chronological replay row

Both redex cells are read on the consecutive original track
graphs. The new selected drawing is contained in the old one
and the two old black corners keep their exact original names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted PlanarHom.MultiGraph Set
open PlanarHom.PlanarityLRRealization

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
