module

public import SymPlGH.Problem.Chronological.ChronologicalBigonSuccessor
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonOpenTrace
public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoCorrect
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoSplice
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import SymPlGH.Source.Map.MapOrbitPortListLast
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord

/-!
# Original corner order at the joined white-bigon host

The paid word is based at the surviving right flag and follows
the inverse face turn. The positive face order uses the same
original incidences in the opposite cyclic direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Source.PermutationSystem Equiv Equiv.Perm

variable {n : ℕ} {S : PermutationSystem (Fin n)} (cut : S.faceDual.DegreeTwoCut)

end SymPlGH.TwoSorted

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted Equiv

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

private def faceTurn (map : MapCode) (well : map.WellFormed) (reverse : Bool) :
    Equiv.Perm (Fin map.dartCount) :=
  if reverse then (map.facePermutation well).symm else map.facePermutation well

end SymPlGH.Record
