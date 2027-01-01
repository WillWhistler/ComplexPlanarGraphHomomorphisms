module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanNumberedPrefix
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRootClock
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanSavedRootPort
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonFaceOrbit
public import SymPlGH.Problem.Live.LiveRootBank

/-!
# Read either new black-bigon decoder in the next live host bank

The fielded cut gives a surviving dark flag on each grafted
root. Its resolved host can contain that original flag inside a
saved passage. The current layout reads the same folded paths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonStackFanRootProgram blackBigonStackFanSavedRootProgram fieldedCheckerboardNumberedRootMoveProgram
  rootWordContainingPortProgram

end SymPlGH.Record
