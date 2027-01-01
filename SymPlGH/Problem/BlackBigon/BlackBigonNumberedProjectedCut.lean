module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedArcTapes

/-!
# Read the actual numbered black-bigon arc inputs

The two flags of the inverse face supply the typed controls of
the grouped replay. The bare factors certify its computed arc
input at the same numbered move.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
