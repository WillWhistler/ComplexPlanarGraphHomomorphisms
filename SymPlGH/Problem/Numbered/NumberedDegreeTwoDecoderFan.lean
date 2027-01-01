module

public import SymPlGH.Problem.Numbered.NumberedRootRosterDistinct
public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripLayout

/-!
# Read distinct decoder visits directly at a numbered splice

The entering root roster is the computed prefix of the same
trace that selects its degree-two move.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev source (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram

end SymPlGH.Record
