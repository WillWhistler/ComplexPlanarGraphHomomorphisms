module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanRead
public import SymPlGH.Problem.Checkerboard.CheckerboardCornerTurnProgram

/-!
# A numbered black bigon has a surviving black fan arm

The next black flag around either original root survives the
four-dart retirement. It occurs in the emitted physical fan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted Equiv.Perm

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram blackBigonOneStripFanProgram

end SymPlGH.Record
