module

public import SymPlGH.Problem.BlackLeaf.BlackLeafBoundArchive
public import SymPlGH.Problem.Numbered.NumberedRootShoreReads

/-!
# The black-leaf archive at the actual chronological clock

The live selector, the numbered root writer and the paid archive
use the same original tip. The paid handles and the generated
shore directory stay aligned at the next clock.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev rootAt (x : Input D) (clock : ℕ) := framedCheckerboardNumberedRootShorePrefix D x clock

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackLeafBoundSuccessorProgram blackLeafBoundArchiveProgram

end SymPlGH.Record
