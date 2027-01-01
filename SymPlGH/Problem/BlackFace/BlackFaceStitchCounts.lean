module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalTrace

/-!
# Numbers of products and counits on the written contours

The selected face and all unopened faces partition the original
black darts. Every edge has one black dart. A cyclic word of
length `m > 0` uses one counit and `m - 1` ordered products.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable (input : PlaneInput)
abbrev BlackFaceStitchCounts.map := publicBlockFaceMap input
open BlackFaceStitchCounts
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

private theorem oldWell : (map input).WellFormed :=
  let graph := input.toOrdinaryInput
  (graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)).1

private abbrev lengthAt (s : PublicBlackDart input) :=
  (MapCode.orbitPortList ((map input).facePermutation (oldWell input)) s.val).length

private abbrev boundary := PublicCheckerboardBoundary input success seed
abbrev BlackFaceStitchCounts.faces := PublicCheckerboardTrace input seed
private abbrev width := publicCheckerboardTraceWidth input seed

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

/-- Count the selected closing counit as well as the other faces. -/
def checkerboardCounitCount : ℕ := Fintype.card (faces input seed) + 1

end SymPlGH.Record
