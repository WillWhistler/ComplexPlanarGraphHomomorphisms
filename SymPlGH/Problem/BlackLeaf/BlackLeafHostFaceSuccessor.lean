module

public import SymPlGH.Problem.BoundHostFaceInvariant
public import SymPlGH.Problem.BlackLeaf.BlackLeafBoundClock

/-!
# Keep the live black face rows through a black leaf

The actual survivor numbering maps each remaining black face
step to its old successor. The retiring face is the entire
host at the original tip, and every other mixed row is kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted Equiv.Perm

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackLeafBoundSuccessorProgram

end SymPlGH.Record
