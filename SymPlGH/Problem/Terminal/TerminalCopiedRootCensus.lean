module

public import SymPlGH.Problem.Terminal.TerminalNumberedCopyReads
public import SymPlGH.Problem.Numbered.NumberedRootRosterDistinct
public import SymPlGH.Problem.ArchivedHostLeafPaths

/-!
# Follow the original decoder names in both terminal COPY contours

The two current root contours have distinct decoder names. Their
opposite shores make the two sets disjoint in the common paid
directory. Applying strips and installing the COPY roots leaves
these names unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram foldedWhiteStepSlotsProgram

end SymPlGH.Record
