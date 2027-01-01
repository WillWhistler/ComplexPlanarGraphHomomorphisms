module

public import SymPlGH.Problem.BoundHostFaceInvariant
public import SymPlGH.Problem.Chronological.ChronologicalBlackBigonGeometry
public import SymPlGH.Problem.BlackBigon.BlackBigonMixedSuccessor

/-!
# Keep the live black face rows through a black bigon

The dual splice changes successors only at arrivals to the
opposite-colour corners. Its numbered successor keeps the
whole original turn on every other black host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted Equiv.Perm SymPlGH.NativeOwner

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonMixedSuccessorProgram

end SymPlGH.Record
