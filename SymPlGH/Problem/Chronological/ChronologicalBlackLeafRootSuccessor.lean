module

public import SymPlGH.Problem.BlackLeaf.BlackLeafBaseRoster
public import SymPlGH.Source.Permutation.PermutationMarkedWordFilter
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord
public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafSurvivors
public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import SymPlGH.Source.Permutation.PermutationSelectedCyclicRow
/-!
# Carry the live root roster through the selected black leaf

The surviving primal turns are first returns at the original flags.
The tip's entire root is retired. The live base keeps its old visits
and receives the grouped host fringe at its old black slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
