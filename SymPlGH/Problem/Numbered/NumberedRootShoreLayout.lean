module

public import SymPlGH.Problem.Numbered.NumberedRootShoreReads
public import SymPlGH.Problem.Live.LiveCornerLayoutRefresh

/-!
# Use the paid shore bindings at the live COPY contact

The printed old dart selects its actual root through the
numbered contour replay. Its public shore determines every
true decoder read used in the refreshed layout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram

end SymPlGH.Record
