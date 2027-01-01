module

public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoCorrect
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoSplice
public import SymPlGH.Source.Map.MapOrbitPortListLast
/-!
# Carry the root roster to the actual next print row

The crosswalk written by the cut agrees with the forest reader of
the next clock. This pins each root orbit to that next row's
original labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
