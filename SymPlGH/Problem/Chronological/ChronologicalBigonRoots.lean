module

public import SymPlGH.Problem.Chronological.ChronologicalBigonCut
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootSuccessor
public import SymPlGH.Problem.Chronological.ChronologicalOriginalCutColours
public import SymPlGH.Problem.RootRetirementProgram
public import SymPlGH.Source.Checkerboard.CheckerboardBigonReturns

/-!
# Carry the root table through either printed bigon

Dual contraction changes each primal vertex by deleting its
retired flags. The writer takes that exact retirement list
from the printed edit, leaving the other root visits in order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Source.Permutation SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_chronologicalBigonRoots := natBitEncoding
abbrev ChronologicalBigonRoots.Edits := optionBitEncoding numericCheckerboardEditBits
open ChronologicalBigonRoots
abbrev ChronologicalBigonRoots.Grafts := listBitEncoding (prodBitEncoding N_chronologicalBigonRoots N_chronologicalBigonRoots)
abbrev ChronologicalBigonRoots.Roots := listBitEncoding (listBitEncoding physicalRootPortBits)
abbrev Step_chronologicalBigonRoots := fieldedCheckerboardStepBits

/-- The printed chronological row is the only source of the
four removed flag addresses. Grafts refer to those old slots. -/
def bigonStepRootRosterProgram :
    Program ((FieldedCheckerboardStep × List (ℕ × ℕ)) × List (List DecoratedRootSlot))
      (List (List DecoratedRootSlot)) (prodBitEncoding (prodBitEncoding Step_chronologicalBigonRoots Grafts) Roots) Roots := by
  let input := projectFirst (prodBitEncoding Step_chronologicalBigonRoots Grafts) Roots
  let roots := projectSecond (prodBitEncoding Step_chronologicalBigonRoots Grafts) Roots
  let step := (projectFirst Step_chronologicalBigonRoots Grafts).comp input
  let edits := (projectSecond N_chronologicalBigonRoots Edits).comp (fieldedCheckerboardStepEditProgram.comp step)
  let edit := (optionGetD numericCheckerboardEditBits (numericCheckerboardEdit 0 [])).comp edits
  let cut := (projectFirst (prodBitEncoding (finBitEncoding 3) (listBitEncoding N_chronologicalBigonRoots))
    (prodBitEncoding (listBitEncoding N_chronologicalBigonRoots) (listBitEncoding N_chronologicalBigonRoots))).comp edit
  let retired := (projectSecond (finBitEncoding 3) (listBitEncoding N_chronologicalBigonRoots)).comp cut
  let grafts := (projectSecond Step_chronologicalBigonRoots Grafts).comp input
  exact rootRetirementProgram.comp ((retired.fanout grafts).fanout roots)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
