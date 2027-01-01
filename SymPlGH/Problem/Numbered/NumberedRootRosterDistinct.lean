module

public import SymPlGH.Problem.Degree.DegreeTwoRootDistinct
public import SymPlGH.Problem.FramedNumberedRootReplay
/-!
# The live numbered root roster has distinct original slots

The two slot kinds retain separate original names. A physical
splice only moves existing slots. Each graft draws a fresh
number from the next free decoder register of the printed move.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram

variable (D : FramedProductData P R)

private abbrev Framed := FieldedNonzeroConnectedInput D.residuePalette

end SymPlGH.Record
