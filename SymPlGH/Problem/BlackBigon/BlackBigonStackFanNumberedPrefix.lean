module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRootRead
public import SymPlGH.Problem.Numbered.NumberedRootShoreLayout

/-!
# Read the numbered roots and bindings after a black-bigon fan

The two freshly allocated decoder names have the handles of the
original grouped arcs. The folded paths accompany the same root
roster and shore table into the next clock.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev source (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonStackFanRootProgram blackBigonProjectedSuccessorProgram
  fieldedCheckerboardNumberedRootShoreMoveProgram fieldedCheckerboardNumberedRootMoveProgram

end SymPlGH.Record
